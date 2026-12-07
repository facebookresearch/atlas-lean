# A quasicentral approximate-unit sequence in a separable ambient algebra

Let $A$ be a separable complex C*-algebra and $J$ a closed two-sided ideal. There is a sequence $u_1\le u_2\le\cdots$ of positive contractions in $J$ with

$$
\|u_nx-x\|\longrightarrow0,
\qquad\|xu_n-x\|\longrightarrow0\quad(x\in J),
\qquad\|[u_n,a]\|\longrightarrow0\quad(a\in A).
$$

It is separability of the ambient algebra that is used here. Existence of an ordinary sequential approximate unit of $J$ (its $\sigma$-unitality) alone does not give the asserted sequence relative to all of $A$.

## Proof sketch

Take countable norm-dense lists in $A$ and in $J$, the latter being a subspace of a separable metric space. From an increasing quasicentral net, choose indices inductively above the previous index and the finitely many thresholds that make the two multiplication errors on the first $n$ ideal elements and the commutator errors on the first $n$ ambient elements less than $1/n$. The contractions give uniform bounds on the difference maps: $\|u_n(x-y)\|\le\|x-y\|$ and $\|[u_n,a-b]\|\le2\|a-b\|$. Together with the corresponding bound for right multiplication, this extends convergence from the dense lists to every element.

## Depends on

- [Complex C*-algebras, not necessarily unital](../../operator-algebras/cstar-foundations/cstar-algebra.md)
- [Closed ideal and quotient in a C*-extension](../basic/cstar-extension.md)

## Proof depends on

- [An increasing quasicentral approximate unit of a closed ideal](quasicentral-ideal-approximate-unit.md)

## Sources

- William Arveson, [*Notes on extensions of C*-algebras*](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-arveson/1970s/1977_Notes_on_extensions_of_Cstar_algebras.pdf), *Duke Mathematical Journal* 44 (1977), 329–355, §1, the sequential clause of Theorem 1 and the dense-list argument, pp. 330–331.
- Bruce Blackadar, [*Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*](https://bruceblackadar.com/Mathematics/Cycr.pdf), Springer, 2006, II.4.2.4–II.4.2.5, p. 87, and II.4.3.2–II.4.3.3, p. 88. For the distinction, the compact operators on a separable infinite-dimensional Hilbert space have an ordinary sequential approximate unit, but not one quasicentral for all bounded operators.
