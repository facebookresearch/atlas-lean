# Cook–Nguyen two-sorted theory V^1

$V^1$ is Cook and Nguyen's two-sorted bounded arithmetic theory for polynomial time, extending $V^0$ by the $\Sigma^B_1$-comprehension axiom scheme (equivalently by $\Sigma^B_1$-number induction), and is finitely axiomatizable.

In the two-sorted language $\mathcal{L}^2_A = \{0, 1, +, \cdot, \le, |\cdot|, =_1, =_2, \in\}$ over $V^0$, recall that a $\Sigma^B_1$-formula has the form $\exists Y_1 \le t_1 \cdots \exists Y_k \le t_k\, \psi$ with $\psi \in \Sigma^B_0$ (possibly with free number and string parameters).

**Definition (Cook–Nguyen).** The two-sorted theory $V^1$ (and more generally $V^i$ for each integer $i \ge 1$) is axiomatized by the basic axioms of $V^0$ together with the $\Sigma^B_1$-comprehension scheme (respectively $\Sigma^B_i$-comprehension):

$$
\Sigma^B_1\text{-}\mathrm{COMP}:\quad \exists X \le y\, \forall z < y\, \bigl(X(z) \leftrightarrow \varphi(z)\bigr),
$$

for every $\Sigma^B_1$-formula $\varphi(z)$ in which the string variable $X$ does not occur free. Equivalently over $V^0$, $V^1$ is axiomatized by $V^0 + \Sigma^B_1\text{-}\mathrm{IND}$, where $\Sigma^B_1\text{-}\mathrm{IND}$ is ordinary number induction

$$
\varphi(0) \wedge \forall x\,(\varphi(x) \to \varphi(x+1)) \to \forall x\, \varphi(x)
$$

for all $\Sigma^B_1$-formulas $\varphi(x)$. By a separate theorem of Cook and Nguyen (using a universal $\Sigma^B_1$ truth/satisfaction predicate), $V^1$ is finitely axiomatizable; it contains the weaker base-language theory $VP$ (also denoted $TV^0$ in $\mathcal{L}^2_A$, whose universal conservative extension in the polynomial-time function language is $VPV$, the two-sorted counterpart of $\mathrm{PV}_1$), and whether $VP = V^1$ is open (by RSUV and KPT, $VP = V^1$ would collapse $\mathrm{PH}$).

## Depends on

- [The two-sorted theories V^0 and VNC^1](../bounded-arithmetic-correspondences/two-sorted-theories-v0-and-vnc1.md)

## Proof depends on

- [The two-sorted theories V^0 and VNC^1](../bounded-arithmetic-correspondences/two-sorted-theories-v0-and-vnc1.md)

## Sources

- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter V, Section V.1, Definition of $V^i$; Chapter VI, Section VI.1: equivalence of $V^0 + \Sigma^B_1\text{-}\mathrm{COMP}$ and $V^0 + \Sigma^B_1\text{-}\mathrm{IND}$ and finite axiomatizability of $V^1$; Chapter VIII, Section VIII.1: $VP \subseteq V^1$).
