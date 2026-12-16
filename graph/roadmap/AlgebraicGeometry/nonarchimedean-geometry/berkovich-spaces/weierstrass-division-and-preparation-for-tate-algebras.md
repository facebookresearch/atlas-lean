# Weierstrass division and preparation theorems for Tate algebras

A $T_n$-distinguished series $g \in T_n(k)$ of order $s \ge 0$ admits unique Euclidean division $f = qg + r$ with $\deg_{T_n}(r) < s$ and is uniquely a unit times a monic Weierstrass polynomial of degree $s$.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field and let $n \ge 1$. Write elements of $T_n(k) = T_{n-1}(k)\langle T_n \rangle$ as $g = \sum_{j=0}^\infty g_j T_n^j$ with $g_j \in T_{n-1}(k)$ and $\|g_j\| \to 0$. A nonzero element $g \in T_n(k)$ is **$T_n$-distinguished of order $s \ge 0$** if $g_s$ is a unit in $T_{n-1}(k)$, $\|g_s\| = \|g\| > 0$, $\|g_j\| \le \|g_s\|$ for all $j < s$, and $\|g_j\| < \|g_s\|$ for all $j > s$ (with $\|g_s^{-1}\| = \|g_s\|^{-1}$).

1. (**Weierstrass division.**) If $g \in T_n(k)$ is $T_n$-distinguished of order $s$, then for every $f \in T_n(k)$ there exist unique $q \in T_n(k)$ and $r \in T_{n-1}(k)[T_n]$ of degree $\deg_{T_n}(r) < s$ (with $r = 0$ if $s = 0$) such that

$$f = qg + r \qquad \text{and} \qquad \|f\| = \max(\|q\|\|g\|, \|r\|).$$

2. (**Weierstrass preparation.**) Under the same hypothesis, there exist a unique unit $u \in T_n(k)^\times$ and a unique monic polynomial $\omega = T_n^s + a_{s-1} T_n^{s-1} + \cdots + a_0 \in T_{n-1}(k)[T_n]$ with $\|a_j\| \le 1$ for $0 \le j < s$ such that $g = u \omega$.

## Depends on

- [Tate algebra and generalized polyradius Gauss norm](tate-algebra-and-gauss-norm.md)

## Proof depends on

- [Tate algebra and generalized polyradius Gauss norm](tate-algebra-and-gauss-norm.md)

## Sources

- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Section 5.2.1 Theorem 2 and Section 5.2.2 Theorem 1, pp. 199–203.
- Siegfried Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, Springer, 2014 ([doi:10.1007/978-3-319-04417-0](https://doi.org/10.1007/978-3-319-04417-0)), Section 2.2, Theorems 7 and 8, pp. 16–18.
