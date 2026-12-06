# Character of an induced representation

Let `k` be a field, `G` a finite group, `S ≤ G`
a subgroup and `ρ` a representation of `S` on a finite-dimensional `k`-vector space `W`. Then the
induced representation `Representation.ind S.subtype ρ` (on `k[G] ⊗[k[S]] W`) is
finite-dimensional, of dimension `[G : S] dim W`, and for every system of representatives `r` of
the right cosets `S x` its character at `g : G` is the sum of `χ_W(r g r⁻¹)` over the
representatives `r` with `r g r⁻¹ ∈ S`. When `|S|` is invertible in `k`, it is
`|S|⁻¹ ∑_{x ∈ G, x⁻¹ g x ∈ S} χ_W(x⁻¹ g x)`, the induced class function
`ClassFunction.induced` (the Frobenius formula).

Etingof et al., *Introduction to representation theory*, arXiv:0901.0827v5, Remark 4.30 and
Theorem 4.32 with the remark after it (p. 55).

Proof. For finite index, $\operatorname{Ind}_S^G W$ is isomorphic to the space of functions $f \colon G \to W$ with
$f(sx) = \rho(s) f(x)$, on which $g$ acts by $(g f)(x) = f(x g)$. Such a function is determined by its values at
representatives $x_1, \dots, x_r$ of the right cosets, which identifies the space with $W^r$. In these coordinates $g$ maps
the block of $Sx_i g$ to the block of $Sx_i$ by $\rho(x_i g x_j^{-1})$, where $Sx_j = Sx_i g$, so only the cosets with
$Sx_i g = Sx_i$ contribute to the trace, each by $\chi_W(x_i g x_i^{-1})$. Finally, for $s \in S$ the element
$(sx) g (sx)^{-1} = s (x g x^{-1}) s^{-1}$ lies in $S$ exactly when $x g x^{-1}$ does, and then
$\chi_W(s x g x^{-1} s^{-1}) = \chi_W(x g x^{-1})$. So each right coset $Sx$ with $x g x^{-1} \in S$ contributes $|S|$ equal
terms to $\sum_{x \in G,\ x g x^{-1} \in S} \chi_W(x g x^{-1})$, which is therefore $|S|$ times the sum over the cosets;
dividing by $|S|$, which needs only that $|S|$ is invertible in $k$, gives the Frobenius formula, after the substitution
$x \mapsto x^{-1}$, which turns $x g x^{-1}$ into $x^{-1} g x$.

## Sources

- E. Kowalski, *An introduction to the representation theory of groups*, American Mathematical Society (2014); corrected
  course notes, ETH Zürich (2025), <https://people.math.ethz.ch/~kowalski/representation-theory-2025.pdf>: §2.3, the model
  (2.22) of the induced representation as the functions $f \colon G \to E$ with $f(hx) = \varrho(h) f(x)$, Proposition
  2.3.11 (its dimension) and Proposition 2.3.15 (a representation permuting such a decomposition is induced); §2.7.5,
  Proposition 2.7.43, formula (2.49), and the remarks after it (the character of an induced representation over any
  field, and the form with $|H|^{-1}$ in characteristic zero).
- P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016); prepublication version,
  <https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf>: §4.3, the definition of $RG \otimes_{RH} V$ and
  Proposition 4.3.1, pp. 54–55 (over any commutative ring $R$, its decomposition into the $|G : H|$ summands
  $g_i \otimes V$, which $G$ permutes, with $H$ the stabilizer of the identity coset $H$, which indexes the summand
  $1 \otimes V$) (Webb's $H$ is the subgroup $S$ above).
