# H-unitality of the underlying rational C*-algebra

Every complex C*-algebra, with its multiplication viewed over Q and no completed bar tensor, is H-unital.

## Proof sketch

The zero algebra has a zero bar complex. Otherwise work in a unital C*-algebra $\widetilde A$: use $A$ itself when it is unital, and its C*-unitization when it is nonunital. In the latter case the coefficient inclusion is isometric, its image is a closed two-sided ideal, and the scalar quotient is $\widetilde A/A\cong\mathbb C$. Thus products of elements of $A$ with bounded functional-calculus elements of $\widetilde A$ lie in $A$.

For finitely many $a_i\in A$, set $h=\sum_i a_i^*a_i$ and $c=h^{1/8}$. Vanishing-at-zero functional calculus gives $c\in A$. For $\epsilon>0$ form

$$
f_\epsilon(h)=(h+\epsilon 1_{\widetilde A})^{-1/4}
$$

in $\widetilde A$, and define $b_i=\lim_{\epsilon\downarrow0}a_i f_\epsilon(h)$. The closed-ideal property puts every approximant and its norm limit in $A$. For continuous $f:[0,\|h\|]\to\mathbb C$, the order bound $a_i^*a_i\le h$ gives

$$
\|a_i f(h)\|\le\sup_{0\le t\le\|h\|}\sqrt t|f(t)|.
$$

The scalar bound

$$
t^{1/4}\left(1-\left(\frac{t}{t+\epsilon}\right)^{1/4}\right)\le\epsilon^{1/4}
$$

gives $\|a_i f_\epsilon(h)-a_i f_\eta(h)\|\le\max\{\epsilon,\eta\}^{1/4}$ for $\epsilon,\eta>0$, so the approximants are norm Cauchy. It also bounds
$\|a_i-a_i f_\epsilon(h)h^{1/4}\|$ by $\|h\|^{1/4}\epsilon^{1/4}$. Consequently $a_i=b_i c^2$.

Write $R_c(x)=xc$. Functional calculus gives
$\|c-c^2(c+\delta1_{\widetilde A})^{-1}\|\le\delta$ for $\delta>0$. Hence $xc^2=0$ implies $xc=0$, and $\ker R_c=\ker R_{c^2}$. Equality of these kernels remains true after tensoring with any $\mathbb Q$-vector space: expand the finitely many first-tensor coefficients in a linearly independent family.

Use the algebraic, uncompleted complex $\operatorname{Bar}_n(A)=A^{\otimes_{\mathbb Q} n}$ for $n\ge1$, $\operatorname{Bar}_0(A)=0$, with the stated differential $\partial$. Take a cycle $z$. For $n\ge2$, write $z=\sum_i\xi_i\otimes a_i$ with $\xi_i\in A^{\otimes_{\mathbb Q}(n-1)}$, and put $u=\sum_i\xi_i\otimes b_i$. For $n=1$, take $a_1=z$ and $u=b_1$. In both cases $z=u\cdot c^2$, where the dot multiplies the last tensor factor. The differential is right $A$-linear. Therefore $\partial z=0$ and the kernel equality give $\partial(u\cdot c)=0$. For $v=u\cdot c$,

$$
\partial(v\otimes c)=\partial v\otimes c+(-1)^{n-1}v\cdot c
                   =(-1)^{n-1}z.
$$

For $n=1$, $\partial v=0$ by definition. Thus every reduced bar cycle is a boundary, proving H-unitality directly.

## Depends on

- [H-unital rational algebras](h-unital-rational-algebra.md)

## Proof depends on

- [Coefficient inclusion into a unitization](../../../Analysis/operator-algebras/operator-k-theory/unitization-coefficient-inclusion.md)
- [The unitization preserves the coefficient norm](../../../Analysis/operator-algebras/operator-k-theory/unitization-coefficient-norm.md)
- [Continuous functional calculus for a normal element](../../../Analysis/operator-algebras/cstar-algebra-structure/functional-calculus/continuous-functional-calculus.md)

## Sources

- Andrei Suslin and Mariusz Wodzicki, Excision in algebraic K-theory and Karoubi’s conjecture, Proceedings of the National Academy of Sciences 87 (1990), 9582–9584, DOI 10.1073/pnas.87.24.9582 — [source edition](https://doi.org/10.1073/pnas.87.24.9582), Theorem 1, p.9582, and Corollary 3, p.9583.
- Bruce Blackadar, Operator Algebras: Theory of C*-Algebras and von Neumann Algebras, Springer, 2006, corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.1.2.1–3, pp.54–55 (C*-unitization and closed ideal); II.2.3.1–2, pp.63–64 (isometric calculus and vanishing at zero); II.3.1.2(vii), 3, 5, 8, pp.65–67 (positive powers and order). The finite-factorization and bar-contraction argument above is the explicit deduction from these passages.
