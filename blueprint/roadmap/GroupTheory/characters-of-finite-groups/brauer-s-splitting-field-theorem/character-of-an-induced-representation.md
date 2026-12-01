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
$Hx_i g = Hx_i$ contribute to the trace, each by $\chi_W(x_i g x_i^{-1})$. Finally, for $h \in H$ the element
$(hx) g (hx)^{-1} = h (x g x^{-1}) h^{-1}$ lies in $H$ exactly when $x g x^{-1}$ does, and then
$\chi_W(h x g x^{-1} h^{-1}) = \chi_W(x g x^{-1})$. So each right coset $Hx$ with $x g x^{-1} \in H$ contributes $|H|$ equal
terms to $\sum_{x \in G,\ x g x^{-1} \in H} \chi_W(x g x^{-1})$, which is therefore $|H|$ times the sum over the cosets;
dividing by $|H|$, which needs only that $|H|$ is invertible in $k$, gives the Frobenius formula.

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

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
  $g_i \otimes V$, which $G$ permutes, with $H$ the stabilizer of $1 \otimes V$).
