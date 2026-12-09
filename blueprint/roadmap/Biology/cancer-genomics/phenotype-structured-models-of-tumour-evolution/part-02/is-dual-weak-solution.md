# Weak solution with a dual time derivative and an $L^2$ initial trace

Functions
$u_c, u_m, h$ with gradient witnesses $Du_c, Du_m, Dh$ form a global weak solution of the
no-flux problem on the spatial domain $\Omega$ (`IsWeakSolution`), and each component $u$
($u_c$, $u_m$ or $h$, with initial datum $u_0$ equal to $u_{c0}$, $u_{m0}$ or $h_0$) also
satisfies:

1. for every $T>0$ there is $c\in L^2(0,T)$ with
    $|\int_{(0,T)}\psi'(t)(\int_\Omega u(t)\phi)dt|\le\int_{(0,T)}|\psi(t)|c(t)\|\phi\|_{H^1}dt$
    for every smooth $\psi:\mathbb R\to\mathbb R$ whose support is compact and contained in
    $(0,T)$ and every $\phi\in L^2(\Omega)$ whose weak partial derivatives $D\phi_i$ on $\Omega$
    lie in $L^2(\Omega)$, where
    $\|\phi\|_{H^1}=(\int_\Omega\phi^2+\sum_i\int_\Omega D\phi_i^2)^{1/2}$ (that is,
    $\partial_tu\in L^2(0,T;H^1(\Omega)')$);
2. $\int_\Omega(u(t)-u_0)^2\to0$ as $t\to0^+$ outside a null set of times (the initial datum is
    taken in $L^2(\Omega)$).

Integrals are Lebesgue integrals, taken to be $0$ when the integrand is not integrable.

## Sources

- P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under acidosis*, arXiv:2106.15241 (2021), Theorem 4.3: regularity (4.13) and weak equations (4.14a)–(4.14c), with the initial data taken in $L^2(\Omega)$.
