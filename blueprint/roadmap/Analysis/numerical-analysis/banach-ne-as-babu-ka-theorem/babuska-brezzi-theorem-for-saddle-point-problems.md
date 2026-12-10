# Babuška–Brezzi theorem for saddle-point problems

Let $V$ and $Q$ be real Hilbert spaces, let $a$ be a bounded bilinear form on $V \times V$ and $b$ a bounded bilinear form on $V \times Q$, and let $\ker B = \{v \in V : b(v, q) = 0 \text{ for all } q \in Q\}$. For continuous linear functionals $f \in V'$ and $g \in Q'$, consider the *saddle-point problem*: find $(u, p) \in V \times Q$ with

$$
a(u, w) + b(w, p) = f(w) \quad \forall w \in V, \qquad b(u, q) = g(q) \quad \forall q \in Q.
$$

**Theorem (Babuška–Brezzi).** The problem has a unique solution $(u, p)$ for every $f$ and $g$ if and only if both of the following hold.
1. $a$ satisfies a lower inf-sup bound and right nondegeneracy on the kernel: there is $\alpha > 0$ such that

    $$
    \sup_{w \in \ker B,\ \|w\| \le 1} |a(v, w)| \ge \alpha\,\|v\| \quad \text{for every } v \in \ker B,
    $$

    and if $w \in \ker B$ has $a(v, w) = 0$ for all $v \in \ker B$, then $w = 0$.
2. $b$ satisfies a lower inf-sup bound in the multiplier variable: there is $\beta > 0$ such that

    $$
    \sup_{v \in V,\ \|v\| \le 1} |b(v, q)| \ge \beta\,\|q\| \quad \text{for every } q \in Q.
    $$

This also covers the zero spaces. If $a$ is right nondegenerate on $\ker B$, then for any $\alpha > 0$ and $\beta > 0$ satisfying the lower bounds in 1 and 2, the solution exists and satisfies

$$
\|u\| \le \frac{1}{\alpha}\|f\| + \frac{1}{\beta}\Bigl(1 + \frac{\|a\|}{\alpha}\Bigr)\|g\|, \qquad
\|p\| \le \frac{1}{\beta}\Bigl(1 + \frac{\|a\|}{\alpha}\Bigr)\|f\| + \frac{\|a\|}{\beta^2}\Bigl(1 + \frac{\|a\|}{\alpha}\Bigr)\|g\|,
$$

where $\|f\|$ and $\|g\|$ are dual norms and $\|a\|$ is the operator norm of $v \mapsto a(v, \cdot)$.

## Background

- [Céa's lemma](../c-a-s-lemma/README.md)
- [Strang's lemma](../strang-s-lemma/README.md)

## Sources

- J.-L. Guermond, course notes for Math 661 (Fall 2015), Part VII, Chapter 30 "Well-posedness and saddle point problems", Texas A&M University, <https://people.tamu.edu/~guermond/M661_FALL_2015/chap30.pdf>:
    - Section 30.2.1: Theorem 30.1, well-posedness if and only if the kernel restriction of $A$ is an isomorphism and $B$ is surjective, with proof;
    - Section 30.2.2: Theorem 30.2 (Babuška–Brezzi), conditions (30.5)–(30.6) and the a priori estimates (30.7) with constants $c_1, \dots, c_4$, stated there for reflexive Banach spaces; this page states the Hilbert-space case;
    - Example 30.9: the Stokes equations.
- D. Boffi, *Mixed finite element methods: a crash course*, Lecture 4 "Stokes, stable pairs, and the solution of saddle-point systems", CIMPA school, 2026, <https://www-dimat.unipv.it/boffi/cimpa2026/lecture4.pdf>: the uniform discrete inf-sup condition for conforming Stokes pairs, the Fortin-operator criterion, and the uniformly stable $P_2$–$P_0$ pair.
