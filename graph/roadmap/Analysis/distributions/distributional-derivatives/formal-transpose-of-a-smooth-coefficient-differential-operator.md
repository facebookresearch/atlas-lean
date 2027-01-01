# Formal transpose of a differential operator with smooth coefficients

Let $U\subseteq\mathbb R^n$ be open and let $m$ be a nonnegative integer. In coordinates, write a linear differential operator on smooth functions on $U$ as

$$
L f=\sum_{|\alpha|\le m}a_\alpha\,\partial^\alpha f,
\qquad a_\alpha\in C^\infty(U;\mathbb C).
$$

Here $\alpha$ is an $n$-tuple of nonnegative integers, $|\alpha|$ is their sum, and $\partial^\alpha$ is the corresponding mixed partial derivative. Test functions are understood as smooth functions on $\mathbb R^n$ with compact support contained in $U$. With the bilinear pairing of functions against tests, the formal transpose is the map $L^\top:C_c^\infty(U;\mathbb C)\to C_c^\infty(U;\mathbb C)$ defined on $U$ by

$$
L^\top\varphi=\sum_{|\alpha|\le m}(-1)^{|\alpha|}\partial^\alpha(a_\alpha\varphi).
$$

## Remarks

The source's claims beyond the statement above. The source defines the transpose of a sequentially continuous linear operator $C_c^\infty(V)\to\mathcal D'(U)$ through the bilinear pairing of distributions with test functions (Dyatlov, 2026, Definition 7.12, p. 84). It contrasts the transpose with the adjoint for the sesquilinear pairing (Dyatlov, 2026, Remark 7.13, p. 84). It states that the transpose of a differential operator of order $m$ on $U$ is again a differential operator of order $m$, given by the same formula on all distributions on $U$ (Dyatlov, 2026, (9.3), p. 97).

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=97), December 1, 2026, §9.1.1, Definition 9.1 and (9.1)–(9.3), p. 97; §7.3, Definition 7.12 and Remark 7.13, p. 84 (bilinear transpose on test functions).
