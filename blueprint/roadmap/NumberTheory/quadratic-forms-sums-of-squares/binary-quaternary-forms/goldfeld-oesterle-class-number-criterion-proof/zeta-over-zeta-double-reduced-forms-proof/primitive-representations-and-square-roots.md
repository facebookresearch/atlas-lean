# Primitive representations by the reduced forms and square roots of the discriminant

Let $D < -4$ be a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), let $Q_D^{\mathrm{réd}}$ be the set of [Gauss-reduced](../../binary-quadratic-forms/is-gauss-reduced.md) forms
$q(x, y) = ax^2 + bxy + cy^2$ with integer coefficients and $b^2 - 4ac = D$, and let $n \ge 1$. Then

$$\sum_{q \in Q_D^{\mathrm{réd}}} \#\{(x, y) \in \mathbb{Z}^2 : \gcd(x, y) = 1,\ q(x, y) = n\} = 2 \cdot \#\{\beta \in \mathbb{Z}/2n\mathbb{Z} : \beta^2 \equiv D \pmod{4n}\},$$

the condition on $\beta$ depending only on $\beta$ modulo $2n$.

The argument (recomputed; it is Dirichlet's count of the representations by a system of representative forms). Let
$\Phi$ be the set of integral forms $(n, \beta, \gamma)$ with $\beta^2 - 4n\gamma = D$ and $0 \le \beta < 2n$; $(n, \beta, \gamma) \mapsto \beta$ is a bijection from
$\Phi$ onto the right-hand set, since $\gamma = (\beta^2 - D)/4n$. Given $q \in Q_D^{\mathrm{réd}}$ and a primitive $(x, y)$ with $q(x, y) = n$, complete
$(x, y)$ to a matrix $\begin{pmatrix} x & u \\ y & v \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$; it transforms $q$ into a form $(n, \beta', \gamma')$ of
discriminant $D$, and changing $(u, v)$ to $(u + tx, v + ty)$ changes $\beta'$ by $2nt$, so exactly one completion gives an element of
$\Phi$. Conversely each element of $\Phi$ is properly equivalent to exactly one reduced form $q$
([each class contains exactly one reduced form](../../binary-quadratic-forms/exists-unique-gauss-reduced-properly-equ.md)), and the first column of a matrix in $\mathrm{SL}_2(\mathbb{Z})$
taking $q$ to it is a primitive representation of $n$ by $q$; two such matrices differ by a proper automorph of $q$, and for $D < -4$ the
proper automorphs of a positive definite form of discriminant $D$ are $\pm 1$ (the solutions of $t^2 - Du^2 = 4$ are $(\pm 2, 0)$). So each
element of $\Phi$ arises from exactly two pairs $(q, (x, y))$, namely $(x, y)$ and $(-x, -y)$.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Gauss-reduced binary quadratic forms](../../binary-quadratic-forms/is-gauss-reduced.md), for $Q_D^{\mathrm{réd}}$

## Proof depends on

- [Each class of positive definite binary forms contains exactly one reduced form](../../binary-quadratic-forms/exists-unique-gauss-reduced-properly-equ.md), for the reduced form of each element of $\Phi$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312), for the reduced forms of discriminant $-d$ and the identity (1.3.2) that this count serves; the argument is recomputed, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
