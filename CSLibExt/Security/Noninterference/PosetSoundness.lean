/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.BigStep
public import CSLibExt.Languages.IMP.Coincidence
public import CSLibExt.Security.InformationFlow.LowEquivalence
import CSLibExt.Languages.IMP.Hoare

/-!
# Noninterference over a partial order of security classes

An IMP location typing assigns classes to a common domain `D` of locations. An IMP state is
represented by a total extension to natural-number locations; the typing rules forbid access
outside `D`, and observations only inspect `D`. Arithmetic uses IMP's natural-number values
and guards are Boolean. There is no allocation, local binding, or I/O.

For any partial order of classes, any observer class, and any well-typed command, two
terminating runs from stores that agree on the observer's locations end in stores that
agree on those locations. There is no finiteness or lattice assumption, and no claim
that the observer cannot distinguish termination or running time.

## References

* Dennis Volpano, Cynthia Irvine, and Geoffrey Smith, *A Sound Type System for Secure Flow
  Analysis*, Journal of Computer Security 4(2–3):167–187, 1996, §3.1, Figures 2–3,
  Lemmas 4.1–4.2, 6.3–6.4 and Theorem 6.8. The typing rules and soundness argument here
  use the fixed-location IMP fragment in place of the paper's block-structured language.
-/

public section

namespace Cslib.Security.InformationFlow

variable {SC : Type*} [PartialOrder SC] {D : Set ℕ}

/-- **Read bounds for security typing.** Given a policy $\Gamma : D \to SC$ into a partially
ordered type, a set of locations `reads` has data class $k$ if each location in `reads` belongs
to $D$ and has class at most $k$. The readers of an IMP expression are its syntactically
occurring locations; an expression with no readers can have any class. This folds covariant
data subtyping and the conversion from a location of class $j$ (a $j\,\mathrm{var}$) to its
value of class $j$ into the read bound. -/
structure PosetReads (Γ : D → SC) (k : SC) (reads : Set ℕ) : Prop where
  /-- **Bound for each read.** A read location is in the typing domain and has class at most `k`. -/
  bound (x : ℕ) (hx : x ∈ reads) : ∃ hD : x ∈ D, Γ ⟨x, hD⟩ ≤ k

/-- **IMP command security typing over a partial order.** Under policy $\Gamma : D \to SC$,
`PosetCmdSecure Γ k c` gives $c$ command type $k\,\mathrm{cmd}$. Skip has every command
type. An assignment to a location in $D$ has the location's command class if its expression
reads only locations in $D$ at or below that class. A sequence types both commands at its
class. A conditional types both branches at its class and a loop types its body at its class;
in each the guard reads only locations in $D$ at or below a class no greater than that command
class. Subsumption changes a command's class only downwards. -/
inductive PosetCmdSecure (Γ : D → SC) : SC → IMP.Cmd → Prop where
  /-- **Skip.** Skip has command type at every class. -/
  | skip (k : SC) : PosetCmdSecure Γ k .skip
  /-- **Assignment.** A write within the domain takes the target's class; all reads must be
  in the domain at or below that class. -/
  | assign {x : ℕ} {a : IMP.AExp} (hx : x ∈ D)
      (ha : PosetReads Γ (Γ ⟨x, hx⟩) {y | a.Occurs y}) :
      PosetCmdSecure Γ (Γ ⟨x, hx⟩) (.assign x a)
  /-- **Sequence.** The two commands and the sequence have a common class. -/
  | seq {k : SC} {a b : IMP.Cmd} (ha : PosetCmdSecure Γ k a) (hb : PosetCmdSecure Γ k b) :
      PosetCmdSecure Γ k (.seq a b)
  /-- **Conditional.** Both branches have the same class, at least the class of the guard. -/
  | ite {g k : SC} {e : IMP.BExp} {a b : IMP.Cmd} (hg : g ≤ k)
      (he : PosetReads Γ g {y | e.Occurs y})
      (ha : PosetCmdSecure Γ k a) (hb : PosetCmdSecure Γ k b) :
      PosetCmdSecure Γ k (.ite e a b)
  /-- **While.** The body has a class at least the class of the guard. -/
  | loop {g k : SC} {e : IMP.BExp} {a : IMP.Cmd} (hg : g ≤ k)
      (he : PosetReads Γ g {y | e.Occurs y}) (ha : PosetCmdSecure Γ k a) :
      PosetCmdSecure Γ k (.while e a)
  /-- **Command subsumption.** A command of class `k` can also be typed at a class `j ≤ k`. -/
  | sub {j k : SC} {c : IMP.Cmd} (hjk : j ≤ k) (hc : PosetCmdSecure Γ k c) :
      PosetCmdSecure Γ j c

variable {Γ : D → SC} {k τ : SC} {s s' t t' : IMP.State}

private theorem agree_on_reads {reads : Set ℕ} (hr : PosetReads Γ k reads) (hk : k ≤ τ)
    (hst : LowEquiv Γ τ (s ∘ Subtype.val) (t ∘ Subtype.val)) {x : ℕ} (hx : x ∈ reads) :
    s x = t x := by
  obtain ⟨hD, hΓ⟩ := hr.bound x hx
  exact lowEquiv_iff.mp hst ⟨x, hD⟩ (hΓ.trans hk)

-- Confinement, pointwise: a command cannot change a location whose class is not above its own.
private theorem preserves_location {c : IMP.Cmd} (hc : PosetCmdSecure Γ k c)
    (hs : IMP.BigStep c s s') (x : D) (hx : ¬ k ≤ Γ x) : s x = s' x := by
  induction hc generalizing s s' with
  | skip => cases hs; rfl
  | assign hy _ =>
      cases hs
      refine (Function.update_of_ne (fun h => hx ?_) _ _).symm
      exact le_of_eq (congrArg Γ (Subtype.ext h)).symm
  | seq _ _ ih₁ ih₂ =>
      cases hs with
      | seq h₁ h₂ => exact (ih₁ h₁ hx).trans (ih₂ h₂ hx)
  | ite _ _ _ _ ih₁ ih₂ =>
      cases hs with
      | iteTrue _ h => exact ih₁ h hx
      | iteFalse _ h => exact ih₂ h hx
  | @loop _ _ e a _ _ _ ih =>
      have hbody : IMP.Valid (fun u => s x = u x ∧ e.eval u = true) a (fun u => s x = u x) := by
        intro u v hu huv
        exact hu.1.trans (ih huv hx)
      exact (IMP.Valid.whileLoop hbody rfl hs).1
  | sub hjk _ ih => exact ih hs (fun h => hx (hjk.trans h))

private theorem confined_agreement {c : IMP.Cmd} (hc : PosetCmdSecure Γ k c)
    (hs : IMP.BigStep c s s') (ht : IMP.BigStep c t t') (hk : ¬ k ≤ τ)
    (hst : LowEquiv Γ τ (s ∘ Subtype.val) (t ∘ Subtype.val)) :
    LowEquiv Γ τ (s' ∘ Subtype.val) (t' ∘ Subtype.val) := by
  refine lowEquiv_iff.mpr fun x hx => ?_
  have h := fun h => hk (le_trans h hx)
  exact (preserves_location hc hs x h).symm.trans
    ((lowEquiv_iff.mp hst x hx).trans (preserves_location hc ht x h))

-- If related states agree on the guard and the body preserves the relation, so does the loop.
private theorem while_preserves_relation {R : IMP.State → IMP.State → Prop}
    {b : IMP.BExp} {c : IMP.Cmd}
    (hguard : ∀ ⦃u v⦄, R u v → b.eval u = b.eval v)
    (hbody : ∀ ⦃u u' v v'⦄, IMP.BigStep c u u' → IMP.BigStep c v v' → R u v → R u' v')
    (hs : IMP.BigStep (.while b c) s s') (ht : IMP.BigStep (.while b c) t t')
    (hst : R s t) : R s' t' := by
  generalize heq : IMP.Cmd.while b c = cmd at hs
  induction hs generalizing t t' with
  | skip | assign | seq | iteTrue | iteFalse => cases heq
  | whileFalse hg =>
      cases heq
      rcases IMP.BigStep.while_iff.mp ht with ⟨_, rfl⟩ | ⟨hg', _, _, _⟩
      · exact hst
      · simp [← hguard hst, hg] at hg'
  | whileTrue hg hb _ _ ih =>
      cases heq
      rcases IMP.BigStep.while_iff.mp ht with ⟨hg', _⟩ | ⟨_, _, hb', hl'⟩
      · simp [← hguard hst, hg] at hg'
      · exact ih hl' (hbody hb hb' hst) rfl

/-- **Noninterference for IMP security typing over an arbitrary partial order.** Let $SC$ be
any partially ordered type of security classes, and let the memories and location typing share
an arbitrary domain $D$ of natural-number locations. Here an IMP state is a total extension
of a memory on $D$; the typing uses only locations in $D$. Let $\tau \in SC$ be the observer
class. If $c$ has command class $k$ under $\Gamma : D \to SC$, both IMP runs of $c$ from
$s$ and $t$ terminate, and $s$ and $t$ agree on every location in $D$ of class at most $\tau$,
then their final stores agree on every such location. This is the fixed-location IMP form
of Volpano, Irvine and Smith, *A Sound Type System for Secure Flow Analysis*, Theorem 6.8;
it does not compare divergence or running time. -/
theorem poset_termination_insensitive_noninterference {c : IMP.Cmd}
    (hc : PosetCmdSecure Γ k c) (hs : IMP.BigStep c s s') (ht : IMP.BigStep c t t')
    (hst : LowEquiv Γ τ (s ∘ Subtype.val) (t ∘ Subtype.val)) :
    LowEquiv Γ τ (s' ∘ Subtype.val) (t' ∘ Subtype.val) := by
  induction hc generalizing s s' t t' with
  | skip => cases hs; cases ht; exact hst
  | @assign x a hx ha =>
      cases hs
      cases ht
      rw [Function.update_comp_eq_of_injective _ Subtype.val_injective (⟨x, hx⟩ : D),
        Function.update_comp_eq_of_injective _ Subtype.val_injective (⟨x, hx⟩ : D)]
      exact hst.update fun hk => (IMP.eval_coincidence s t).1 a (fun _ => agree_on_reads ha hk hst)
  | seq _ _ ih₁ ih₂ =>
      cases hs with
      | seq hs₁ hs₂ =>
          cases ht with
          | seq ht₁ ht₂ => exact ih₂ hs₂ ht₂ (ih₁ hs₁ ht₁ hst)
  | @ite g k e a b hg he ha hb ih₁ ih₂ =>
      by_cases hk : k ≤ τ
      · have heq := (IMP.eval_coincidence s t).2 e
          (fun _ => agree_on_reads he (hg.trans hk) hst)
        rcases IMP.BigStep.ite_iff.mp hs with ⟨hsb, hs₁⟩ | ⟨hsb, hs₂⟩ <;>
          rcases IMP.BigStep.ite_iff.mp ht with ⟨htb, ht₁⟩ | ⟨htb, ht₂⟩
        · exact ih₁ hs₁ ht₁ hst
        · simp [← heq, hsb] at htb
        · simp [← heq, hsb] at htb
        · exact ih₂ hs₂ ht₂ hst
      · exact confined_agreement (.ite hg he ha hb) hs ht hk hst
  | @loop g k e a hg he ha ih =>
      by_cases hk : k ≤ τ
      · exact while_preserves_relation (fun {u v} h => (IMP.eval_coincidence u v).2 e
          (fun _ => agree_on_reads he (hg.trans hk) h)) (fun {_ _ _ _} h₁ h₂ => ih h₁ h₂) hs ht hst
      · exact confined_agreement (.loop hg he ha) hs ht hk hst
  | sub _ _ ih => exact ih hs ht hst

end Cslib.Security.InformationFlow
