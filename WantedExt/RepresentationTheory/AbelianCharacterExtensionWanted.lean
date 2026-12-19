/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SemidirectProduct
public import MathlibExt.GroupTheory.AbelianRepresentation

@[expose] public section

namespace WantedExt.RepresentationTheory.AbelianCharacterExtensionWanted

/-- **Extending an abelian character over its stabilizer.** Let $H$ be a finite group,
$A$ a finite abelian group, and $\alpha : H \to \operatorname{Aut}(A)$ a group
homomorphism. On $\widehat A = \operatorname{Hom}(A,\mathbb C^\times)$, let $H$ act by
$(h\cdot y)(a)=y(\alpha(h^{-1})(a))$ for all $h\in H$, $y\in\widehat A$ and $a\in A$.
For $x\in\widehat A$, let $H_x$ be its stabilizer and restrict $\alpha$ to $H_x$.
There is a group homomorphism $\widetilde x:A\rtimes H_x\to\mathbb C^\times$
with $\widetilde x(a,s)=x(a)$ for all $a\in A$ and $s\in H_x$, whose restriction
along $a\mapsto(a,1)$ is $x$. The representation
$V=\mathbb C_{\widetilde x}$, in which $g$ acts on $\mathbb C$ by multiplication
by $\widetilde x(g)$, has complex dimension $1$ and character
$\chi_V(g)=\widetilde x(g)$, with values viewed in $\mathbb C$.

Sources: T. Ceccherini-Silberstein, F. Scarabotti and F. Tolli,
Homogeneous spaces of semidirect products and finite Gelfand pairs,
https://arxiv.org/pdf/2405.08371v1, §4, p. 9, equation (4.1) and the extension
immediately following it, https://doi.org/10.1007/s11139-025-01220-5;
G. Venkataraman, On irreducibility of induced modules and an adaptation of the
Wigner–Mackey method of little groups, https://arxiv.org/pdf/0908.0026v1,
§4, p. 8, construction before Theorem 4.1;
A. Singh, Representation Theory of Finite Groups, arXiv:1001.0462v2,
Chapter 21, p. 97, before Theorem 21.3. -/
theorem_wanted abelian_character_extends_to_stabilizer
    (H A : Type*) [Group H] [Finite H] [CommGroup A] [Finite A]
    (α : H →* MulAut A) [MulAction H (A →* ℂˣ)]
    (hdual : ∀ (h : H) (y : A →* ℂˣ) (a : A),
      (h • y) a = y (α h⁻¹ a))
    (x : A →* ℂˣ) :
    ∃ xExt : A ⋊[α.comp (MulAction.stabilizer H x).subtype]
        (MulAction.stabilizer H x) →* ℂˣ,
      (∀ (a : A) (s : MulAction.stabilizer H x), xExt ⟨a, s⟩ = x a) ∧
      xExt.comp SemidirectProduct.inl = x ∧
      let V := FDRep.ofMonoidHom ((Units.coeHom ℂ).comp xExt)
      Module.finrank ℂ V = 1 ∧ V.character = fun g => (xExt g : ℂ)

end WantedExt.RepresentationTheory.AbelianCharacterExtensionWanted
