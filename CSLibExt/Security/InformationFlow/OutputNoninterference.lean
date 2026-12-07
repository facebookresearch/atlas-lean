/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.OutputKnowledge
public import Mathlib.Order.SetNotation

/-!
# Termination-insensitive noninterference for programs with output

A program runs in a labelled transition system on command and memory pairs, with at most one
outgoing label–successor pair at each configuration. For each initial low memory, observing
another output can narrow the possible initial high memories, but its value must not reveal
more than the fact that there was another output. No condition is imposed on what can be learned
from observing that no further output occurs. Normal termination and stuckness are both
represented by a terminal configuration, so the model does not distinguish them; since every
transition emits an output, it does not model silent divergence.

## References

* Aslan Askarov, Sebastian Hunt, Andrei Sabelfeld and David Sands,
  *Termination-Insensitive Noninterference Leaks More Than Just a Bit*,
  Computer Security – ESORICS 2008, Springer, 2008, §2, Definition 5 and Proposition 1(4)
  (https://www.cse.chalmers.se/~andrei/esorics08.pdf).
-/

@[expose] public section

namespace Cslib.Security.InformationFlow

variable {Cmd Low High Out : Type*}
variable (lts : {lts : LTS (Cmd × (Low × High)) Out //
  ∀ q, Set.Subsingleton {p : Out × (Cmd × (Low × High)) | lts.Tr q p.1 p.2}}) (c : Cmd)

/-- **Termination-insensitive noninterference for programs with output.** In a labelled
transition system with at most one outgoing label–successor pair at each configuration,
a command `c` satisfies this property if, for every initial low memory `low`, finite output
prefix `trace` (possibly empty), and output `o`, whenever `trace ++ [o]` is possible from some
initial high memory, its knowledge set equals the union of the knowledge sets of all
`trace ++ [o']`, over outputs `o'`. These are unmarked observations: the trace need not be
maximal, and nothing is required of the knowledge gained by observing $\Uparrow$. See Askarov,
Hunt, Sabelfeld and Sands (2008), §2, Definitions 2–3 and 5. -/
def TerminationInsensitiveNoninterference : Prop :=
  ∀ (low : Low) (trace : List Out) (o : Out),
    (outputKnowledge lts.val c low (trace ++ [o], false)).Nonempty →
      outputKnowledge lts.val c low (trace ++ [o], false) =
        ⋃ o', outputKnowledge lts.val c low (trace ++ [o'], false)

/-- **Characterization by the next output.** In a labelled transition system with at most one
outgoing label–successor pair at each configuration, `c` satisfies termination-insensitive
noninterference exactly when, for each fixed initial low memory, two finite runs of `c` with
possibly different initial high memories that both emit a common prefix and one more output
emit the same next value. A run that cannot extend the prefix places no constraint on that value.
See Askarov, Hunt, Sabelfeld and Sands (2008), §2, Proposition 1(4). -/
theorem terminationInsensitiveNoninterference_iff :
    TerminationInsensitiveNoninterference lts c ↔
      ∀ (low : Low) (trace : List Out) (a b : Out),
        (∃ high q, lts.val.MTr (c, low, high) (trace ++ [a]) q) →
        (∃ high q, lts.val.MTr (c, low, high) (trace ++ [b]) q) → a = b := by
  have uniqueStep (q t u : Cmd × (Low × High)) (a b : Out)
      (ha : lts.val.Tr q a t) (hb : lts.val.Tr q b u) : (a, t) = (b, u) :=
    lts.property q ha hb
  constructor
  · rintro h low trace a b ⟨high₁, q₁, ha⟩ ⟨high₂, q₂, hb⟩
    let : lts.val.Deterministic :=
      ⟨fun q a t u ha hb => congrArg Prod.snd (uniqueStep q t u a a ha hb)⟩
    have hEq := h low trace a ⟨high₁, mem_outputKnowledge_unmarked_iff.mpr ⟨q₁, ha⟩⟩
    have hmem : high₂ ∈ outputKnowledge lts.val c low (trace ++ [a], false) := by
      rw [hEq]
      exact Set.mem_iUnion.mpr ⟨b, mem_outputKnowledge_unmarked_iff.mpr ⟨q₂, hb⟩⟩
    obtain ⟨_, ha'⟩ := mem_outputKnowledge_unmarked_iff.mp hmem
    obtain ⟨p₁, hpre₁, hlast₁⟩ := ha'.split
    obtain ⟨p₂, hpre₂, hlast₂⟩ := hb.split
    rw [LTS.Deterministic.eq_of_mTr hpre₁ hpre₂] at hlast₁
    exact congrArg Prod.fst (uniqueStep _ _ _ a b
      (LTS.MTr.single_invert _ _ _ _ hlast₁) (LTS.MTr.single_invert _ _ _ _ hlast₂))
  · intro h low trace a ha
    have ha' : ∃ high q, lts.val.MTr (c, low, high) (trace ++ [a]) q :=
      let ⟨high, hhigh⟩ := ha
      let ⟨q, hq⟩ := mem_outputKnowledge_unmarked_iff.mp hhigh
      ⟨high, q, hq⟩
    refine Set.Subset.antisymm (fun _ hh => Set.mem_iUnion.mpr ⟨a, hh⟩) ?_
    intro high hhigh
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hhigh
    obtain ⟨q, hq⟩ := mem_outputKnowledge_unmarked_iff.mp hb
    rwa [h low trace a b ha' ⟨high, q, hq⟩]

end Cslib.Security.InformationFlow
