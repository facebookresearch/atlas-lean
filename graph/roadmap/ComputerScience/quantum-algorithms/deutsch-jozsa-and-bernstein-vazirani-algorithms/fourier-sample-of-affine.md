# Bernstein–Vazirani algorithm

If $f(x) = s\cdot x + b$ for all $x \in \mathbb{Z}_2^n$, then
one query of Fourier sampling produces exactly the state $(-1)^b |s\rangle$. In coordinates, for
bitstrings $s, t$ and a bit $\beta$ with $f(x) = s \cdot x \oplus \beta$, the normalized sum
$2^{-n} \sum_x (-1)^{t \cdot x} (-1)^{f(x)}$ is $(-1)^\beta$ when $t = s$ and $0$ otherwise.

## Sources

- E. Bernstein and U. Vazirani, "Quantum complexity theory", SIAM Journal on Computing 26 (1997), 1411–1473; author-hosted version dated September 8, 1997 (https://people.eecs.berkeley.edu/~vazirani/pubs/bv.pdf), Section 8.4. Theorem numbers on this page refer to that version.
- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, "Quantum algorithms revisited", Proceedings of the Royal Society of London A 454 (1998), 339–354; arXiv:quant-ph/9708016v1, Section 3, equations (3.1)–(3.9).
