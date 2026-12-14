/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.TheoryOfComputation.MyhillCreative

/-!
# Completeness of creative sets with partial productive witnesses
-/

@[expose] public section

namespace Cslib.CreativeCompleteWanted

open Cslib.Decidability Cslib.MyhillCreativeWanted Encodable Denumerable
open Nat.Partrec (Code)

/-- **Creative sets are many-one complete.** Let $P$ be a recursively enumerable set of
natural numbers with productive complement: a partial computable function, on any index
$e$ with $W_e$ disjoint from $P$, halts and returns a number outside both sets. Then every
recursively enumerable set $Q$ of natural numbers many-one reduces to $P$.

Source: A. W. Miller, [*Lecture Notes in Recursion
Theory*](https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf), December 3, 2008,
§14, Definitions 14.1–14.2 and Theorem 14.3, pp. 33–34, for a total productive witness; the
partial-witness version is proved here. -/
theorem creative_complete :
    ∀ {P : ℕ → Prop}, Creative P → ∀ {Q : ℕ → Prop}, REPred Q → ManyOneReducible Q P := by
  rintro P ⟨hP, f, hf, hprod⟩ Q hQ
  -- Construct an index t(e) that waits for f(t(e)) before enumerating W_e.
  have ht : Computable fun p : Code × ℕ ↦ encode (Code.curry p.1 p.2.unpair.1) :=
    Computable.encode.comp (Code.primrec₂_curry.to_comp.comp Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
  have heval : Partrec fun p : Code × ℕ ↦ (ofNat Code p.2.unpair.1).eval p.2.unpair.2 :=
    Code.eval_part.comp ((Computable.ofNat Code).comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have hgate : Partrec fun p : Code × ℕ ↦
      (f (encode (Code.curry p.1 p.2.unpair.1))).bind fun _ ↦
        (ofNat Code p.2.unpair.1).eval p.2.unpair.2 :=
    (hf.comp ht).bind (heval.comp Computable.fst).to₂
  obtain ⟨d, hd⟩ := Code.fixed_point₂ hgate.to₂
  let t (e : ℕ) := encode (Code.curry d e)
  have htc : Computable t := Computable.encode.comp
    (Code.primrec₂_curry.to_comp.comp (Computable.const d) Computable.id)
  have hW (e n : ℕ) : enumRE (t e) n ↔ (f (t e)).Dom ∧ enumRE e n := by
    simp only [enumRE, t, ofNat_encode, Code.eval_curry, hd, Nat.unpair_pair, Part.bind_dom,
      exists_prop]
  -- Divergence would make W_{t(e)} empty, forcing convergence by productivity.
  have halts (e : ℕ) : (f (t e)).Dom := by
    by_contra h
    exact h (hprod (t e) (fun n hn ↦ (h ((hW e n).mp hn).1).elim)).choose
  let q (e : ℕ) := (f (t e)).get (halts e)
  have hq : Computable q := (hf.comp htc).of_eq_tot fun e ↦ Part.get_mem (halts e)
  have htotal (e : ℕ) (he : ∀ n, enumRE e n → ¬ P n) : ¬ P (q e) ∧ ¬ enumRE e (q e) := by
    obtain ⟨_, hout, hnew⟩ := hprod (t e) (fun n hn ↦ he n ((hW e n).mp hn).2)
    exact ⟨hout, fun hn ↦ hnew ((hW e _).mpr ⟨halts e, hn⟩)⟩
  obtain ⟨hiso, hone, hmany⟩ := myhill_creative hP
  exact (hmany.mp (hone.mp (hiso.mp ⟨q, hq, htotal⟩))).2 Q hQ

end Cslib.CreativeCompleteWanted
