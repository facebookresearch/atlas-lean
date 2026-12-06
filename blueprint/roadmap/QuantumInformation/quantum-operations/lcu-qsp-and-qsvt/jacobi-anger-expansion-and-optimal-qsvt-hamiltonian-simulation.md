# Jacobi–Anger expansion and optimal QSVT Hamiltonian simulation

Truncating the Jacobi–Anger series $e^{-i\tau x} = \sum_k (-i)^k J_k(\tau) T_k(x)$ at degree $R = \Theta\bigl(|\tau| + \frac{\log(1/\varepsilon)}{\log(e + \log(1/\varepsilon)/|\tau|)}\bigr)$ approximates $e^{-i\tau x}$ within $\varepsilon$ on $[-1, 1]$; via QSVT this simulates block-encoded $e^{-itH}$ in $O\bigl(\alpha|t| + \frac{\log(1/\varepsilon)}{\log(e + \log(1/\varepsilon)/(\alpha|t|))}\bigr)$ queries.

Let $\tau \in \mathbb{R} \setminus \{0\}$ and $\varepsilon \in (0, 1/2)$. For $t > 0$ and $\delta \in (0, 1)$, let $r(t, \delta) \ge t$ denote the unique real solution of $\delta = (t / r)^r$ (Gilyén–Su–Low–Wiebe 2019, arXiv:1806.01838v1, Lemma 59), which satisfies $r(t, \delta) = \Theta\bigl(t + \frac{\ln(1/\delta)}{\ln(e + \ln(1/\delta)/t)}\bigr)$.

**(1) Truncated Jacobi–Anger polynomial approximation.** (Low–Chuang 2017; Gilyén–Su–Low–Wiebe 2019, arXiv:1806.01838v1, Lemma 57) For $x \in [-1, 1]$, the Bessel–Chebyshev Jacobi–Anger series

$$
\cos(\tau x) = J_0(\tau) + 2 \sum_{k=1}^{\infty} (-1)^k J_{2k}(\tau)\, T_{2k}(x), \qquad \sin(\tau x) = 2 \sum_{k=0}^{\infty} (-1)^k J_{2k+1}(\tau)\, T_{2k+1}(x)
$$

converges uniformly on $[-1, 1]$. Truncating at $R = \left\lfloor \frac{1}{2}\, r\!\left(\frac{e|\tau|}{2},\, \frac{5\varepsilon}{4}\right) \right\rfloor$ yields real even and odd polynomials $P_{\cos}$ (degree $2R$) and $P_{\sin}$ (degree $2R + 1$) satisfying

$$
\max_{x \in [-1, 1]} \bigl|\cos(\tau x) - P_{\cos}(x)\bigr| \le \varepsilon, \qquad \max_{x \in [-1, 1]} \bigl|\sin(\tau x) - P_{\sin}(x)\bigr| \le \varepsilon.
$$

**(2) Optimal QSVT Hamiltonian simulation.** (Low–Chuang 2017; Gilyén–Su–Low–Wiebe 2019, arXiv:1806.01838v1, Theorem 58) Given an $(\alpha, a, 0)$-block-encoding $U$ of a Hermitian Hamiltonian $H$, applying QSVT separately to the rescaled even and odd polynomials $\frac{1}{2} P_{\cos}$ and $\frac{1}{2} P_{\sin}$ (with $\tau = \alpha t$ and precision $\varepsilon/4$), combining them via a $1$-qubit LCU, and amplifying by robust oblivious amplitude amplification implements a $(1, a + 2, \varepsilon)$-block-encoding of $e^{-itH}$ using

$$
O\!\left(\alpha |t| + \frac{\log(1/\varepsilon)}{\log\bigl(e + \log(1/\varepsilon)/(\alpha|t|)\bigr)}\right)
$$

queries to $U$ and $U^\dagger$—achieving optimal additive scaling in both $\alpha |t|$ and $\varepsilon$.

## Proof sketch

Using $|T_k(x)| \le 1$ on $[-1, 1]$ and the Bessel-function bound $|J_k(\tau)| \le \frac{1}{k!}(|\tau|/2)^k \le \left(\frac{e|\tau|}{2k}\right)^k$, the tail $2\sum_{k > R} |J_{2k}(\tau)|$ is dominated by a geometric series with first term at most $\frac{4}{5}\cdot \frac{5\varepsilon}{4} = \varepsilon$ once $2R + 2 \ge r(e|\tau|/2, 5\varepsilon/4)$ (Gilyén et al. Lemma 57 and Lemma 59). Rescaling by $1/2$ ensures the approximating polynomials have magnitude strictly bounded by $1$ on $[-1, 1]$, enabling QSVT to block-encode $\frac{1}{2}\cos(\alpha t H/\alpha)$ and $\frac{1}{2}\sin(\alpha t H/\alpha)$ in $O(R)$ queries each; an LCU combination forms a $(2, a+2, \varepsilon/2)$-block-encoding of $e^{-itH}$, which $O(1)$ rounds of oblivious amplitude amplification boost to a $(1, a+2, \varepsilon)$-block-encoding.

## Depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)

## Proof depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)
- [Linear combination of block-encodings lemma](lcu-block-encoding-lemma.md)
- [Oblivious amplitude amplification](oblivious-amplitude-amplification.md)

## Sources

- G. H. Low and I. L. Chuang, *Optimal Hamiltonian simulation by quantum signal processing*, Phys. Rev. Lett. 118 (2017), 010501, equations (1)–(6). <https://doi.org/10.1103/PhysRevLett.118.010501>
- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Lemmas 57 and 59, Theorem 58). <https://doi.org/10.1145/3313276.3316366>
