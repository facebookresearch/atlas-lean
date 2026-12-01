# Character of an induced representation

Let $k$ be a field, $G$ a finite group, $H \le G$ a subgroup, and $\rho$ a representation of $H$ on a finite-dimensional
$k$-vector space $W$, with character $\chi_W(h) = \operatorname{tr} \rho(h)$. The induced representation
$\operatorname{Ind}_H^G W = k[G] \otimes_{k[H]} W$ of $G$ is finite-dimensional, of dimension $[G : H] \dim W$, and its character is

$$\operatorname{tr}\big(\operatorname{Ind}_H^G \rho\,(g)\big) = \sum_{Hx \in H \backslash G,\ x g x^{-1} \in H} \chi_W(x g x^{-1})$$

for every $g \in G$, the sum running over the right cosets $Hx$ with $x g x^{-1} \in H$, for one representative $x$ of each
(the summand does not depend on the choice). When $|H|$ is invertible in $k$, this is
$|H|^{-1} \sum_{x \in G,\ x g x^{-1} \in H} \chi_W(x g x^{-1})$, the Frobenius formula.

Proof. For finite index, $\operatorname{Ind}_H^G W$ is isomorphic to the space of functions $f \colon G \to W$ with
$f(hx) = \rho(h) f(x)$, on which $g$ acts by $(g f)(x) = f(x g)$. Such a function is determined by its values at
representatives $x_1, \dots, x_r$ of the right cosets, which identifies the space with $W^r$. In these coordinates $g$ maps
the block of $Hx_i g$ to the block of $Hx_i$ by $\rho(x_i g x_j^{-1})$, where $Hx_j = Hx_i g$, so only the cosets with
$Hx_i g = Hx_i$ contribute to the trace, each by $\chi_W(x_i g x_i^{-1})$. Each right coset has $|H|$ elements, and
$\chi_W(h x g x^{-1} h^{-1}) = \chi_W(x g x^{-1})$, which gives the Frobenius formula.

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to
  representation theory*, [arXiv:0901.0827v5](https://arxiv.org/abs/0901.0827v5): §4.8, Definition 4.28, p. 54, and
  Remark 4.30, p. 55 (the induced representation and its dimension); §4.9, Theorem 4.32 (the Mackey formula), the Remark
  after it (the form with $|H|^{-1}$) and its proof, p. 55; and §4.10, the Exercise, part (d), p. 57 (the isomorphism of
  the induced representation, defined there as the $H$-equivariant functions $G \to W$, with $k[G] \otimes_{k[H]} W$).
