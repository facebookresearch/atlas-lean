# Finite-place norm bound for the first nonzero jet

Let $(A,L)$ be a polarized abelian variety over a number field $k$, with $L$ an ample line bundle representing the polarization. Let $\mathcal A$ be a smooth, separated group scheme of finite type over $\operatorname{Spec}\mathcal O_k$, where $\mathcal O_k$ is the ring of integers of $k$, with generic fiber identified with $A$. Assume that $L$ extends to a line bundle $\mathcal L$ on $\mathcal A$ with a chosen trivialization along the identity section. Fix a finite place $v$ above the rational prime $p$, let $k_v$ be the completion, write $\mathcal O_v$ for its valuation ring, and use the absolute value $|p|_v=p^{-1}$. For an integer $n\ge 1$, equip $H^0(A,L^{\otimes n})\otimes_k k_v$ with the norm of the full lattice $\Lambda_v=H^0(\mathcal A,\mathcal L^{\otimes n})\otimes_{\mathcal O_k}\mathcal O_v$. For a full lattice $M$, this means $\|w\|_M=\min\{|\lambda|_v:\lambda\in k_v^\times,\ w\in\lambda M\}$ for $w\ne 0$ and $\|0\|_M=0$.

Let $s\ne 0$ be a global section of $L^{\otimes n}$ and let $\ell$ be its vanishing order at the origin $0_A$, so its order-$\ell$ jet is its first nonzero jet. Set $\mathcal A_v=\mathcal A\times_{\mathcal O_k}\mathcal O_v$, let $\epsilon_v$ be its identity section, and put $C_v=\epsilon_v^*\Omega^1_{\mathcal A_v/\mathcal O_v}$. Via the chosen trivialization of $\mathcal L$ at the identity, the jet lies in $\operatorname{Sym}^{\ell}_{\mathcal O_v}(C_v)\otimes_{\mathcal O_v}k_v$. Its norm for the symmetric-power lattice satisfies

$$\bigl\|\operatorname{jet}_{0_A}^{\ell}(s)\bigr\|_{\operatorname{Sym}^{\ell}_{\mathcal O_v}(C_v)}\le \|s\|_{\Lambda_v}.$$

## Depends on

- [Abelian Scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Algebraic jet of a section along a smooth closed section](algebraic-section-jet.md)

## Proof depends on

None.

## Sources

- É. Gaudron and G. Rémond, Théorème des périodes et degrés minimaux d'isogénies, Comment. Math. Helv. 89 (2014), 343–403, doi:10.4171/CMH/322, arXiv:1105.1230v1, §6.7.1, equation (9), p. 22; §6.1, equation (1), p. 17.
