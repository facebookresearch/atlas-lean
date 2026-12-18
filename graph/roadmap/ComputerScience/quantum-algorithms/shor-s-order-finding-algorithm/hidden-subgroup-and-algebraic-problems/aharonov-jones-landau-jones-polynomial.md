# Aharonov–Jones–Landau: quantum approximation of the Jones polynomial

Aharonov, Jones and Landau gave an efficient quantum algorithm that approximates the Jones polynomial of the plat closure of a braid at the root of unity $e^{2\pi i/k}$, to an additive error that is a fixed fraction of the natural scale given by the Temperley–Lieb path-model representation.

**Theorem (Aharonov–Jones–Landau, 2009).** Fix an integer $k \ge 3$, let $t = e^{2\pi i/k}$, let $A$ be the fourth root of $t^{-1}$ for which $d := -A^2 - A^{-2} = 2\cos(\pi/k)$, and let $\lambda_\ell = \sin(\pi \ell/k)$ for $1 \le \ell \le k - 1$. For an even number $n \ge 2$ of strands, let $P_{n,k,\ell}$ be the set of walks of $n$ steps on the path graph with vertices $1, \dots, k-1$ that start at vertex $1$ and end at vertex $\ell$, let $H_{n,k}$ be the Hilbert space with orthonormal basis all such walks (any endpoint), and let

$$
N_{n,k} = \sum_{\ell = 1}^{k-1} \lambda_\ell\, |P_{n,k,\ell}| .
$$

Let $\rho : B_n \to U(H_{n,k})$ be the unitary path-model (Jones–Wenzl) representation of the braid group at $A$, let $\alpha \in P_{n,k,1}$ be the walk $1, 2, 1, 2, \dots, 1$, and for a braid $b \in B_n$ let $b^{\mathrm{pl}}$ be its plat closure equipped with an explicitly specified link orientation (e.g., passed as part of the input, or assigned by a fixed deterministic convention on the link components of $b^{\mathrm{pl}}$), with writhe $w(b^{\mathrm{pl}})$ determined by that orientation. Then the Jones polynomial $V_L(t) = (-A)^{3w(L)} \langle L \rangle$ (with $\langle L \rangle$ the Kauffman bracket) satisfies

$$
V_{b^{\mathrm{pl}}}(t) = (-A)^{3 w(b^{\mathrm{pl}})}\, \frac{d^{3n/2 - 1} \lambda_1}{N_{n,k}}\, \langle \alpha | \rho(b) | \alpha \rangle ,
$$

so $|V_{b^{\mathrm{pl}}}(t)| \le d^{3n/2-1}\lambda_1 / N_{n,k}$. There is a quantum algorithm which, given $k$, the even number $n$, a word of length $m$ in the standard generators $\sigma_1^{\pm 1}, \dots, \sigma_{n-1}^{\pm 1}$ representing $b$ together with the orientation of $b^{\mathrm{pl}}$ (from which $w(b^{\mathrm{pl}})$ is computed classically in time polynomial in $n$ and $m$), and $\varepsilon, \eta \in (0, 1)$, runs in time polynomial in $n$, $m$, $k$, $1/\varepsilon$ and $\log(1/\eta)$ and outputs a complex number $Z$ with

$$
\bigl| Z - V_{b^{\mathrm{pl}}}(t) \bigr| \le \varepsilon\, \frac{d^{3n/2 - 1} \lambda_1}{N_{n,k}}
$$

with probability at least $1 - \eta$. Since $\lambda_1 \le d$ for $k \ge 3$, this implies the source's error bound $\varepsilon d^{3n/2}/N_{n,k}$.

## Expansion

The path-model representation sends the Temperley–Lieb generators $E_i$ to explicit operators $\Phi_i$ that act on steps $i, i+1$ of a walk with coefficients built from the $\lambda_\ell$, and sends $\sigma_i$ to $A \Phi_i + A^{-1} I$ (the source's Definition 2.5); this operator is unitary because $|A| = 1$, $\Phi_i^{\dagger} = \Phi_i$, $\Phi_i^2 = d \Phi_i$ and $d = -A^2 - A^{-2}$, so $(A \Phi_i + A^{-1} I)(A^{-1} \Phi_i + A I) = I + (d + A^2 + A^{-2})\Phi_i = I$. Encoding a walk by its $n$ step directions puts $H_{n,k}$ inside $n$ qubits, and each $\rho(\sigma_i^{\pm 1})$ becomes a gate controlled by the position reached before step $i$, computable to exponential precision. The weighted trace $\mathrm{Tr}_n(W) = N_{n,k}^{-1} \sum_\ell \lambda_\ell \operatorname{Tr}(W|_{H_{n,k,\ell}})$ is a Markov trace, so by uniqueness of the Markov trace it equals the Kauffman-diagram trace; the plat closure of $b$ is the trace closure of the tangle obtained by capping $b$, and $|\alpha\rangle\langle\alpha| = \Phi_1 \Phi_3 \cdots \Phi_{n-1} / d^{n/2}$ (the source's Claim 3.8) gives the displayed identity. The Hadamard test produces independent random variables in $[-1, 1]$ with mean $\operatorname{Re}\langle\alpha|\rho(b)|\alpha\rangle$, and a variant gives the imaginary part; averaging $O(\varepsilon^{-2}\log(1/\eta))$ samples and Hoeffding's inequality give the error and confidence. The same paper's Theorem 1.1 is a separate trace-closure algorithm for $b \in B_n$ with error $\varepsilon d^{n-1}$, obtained by sampling walks with weights $\lambda_\ell$; it is context here, not part of this node's claim.

Key unstated prerequisites needed before this node is ready for formalization:

- The Temperley–Lieb algebra $TL_n(d)$, the Kauffman bracket representation of the braid group, and the Jones polynomial with its writhe normalization.
- The unitary path-model representation at $A$ with $d = 2\cos(\pi/k)$, and the uniqueness of the Markov trace.
- The isotopy between the plat closure of $b$ and the trace closure of the capped tangle.
- The Hadamard test, Hoeffding's inequality, and efficient approximate implementation of the representation's gates.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Aharonov, V. Jones and Z. Landau, “A Polynomial Quantum Algorithm for Approximating the Jones Polynomial”, *Algorithmica* 55(3) (2009), 395–421, [doi:10.1007/s00453-008-9168-0](https://doi.org/10.1007/s00453-008-9168-0) (Theorem 1.2 (plat closure), with Definitions 2.7–2.10 and 3.1–3.3, algorithm Approximate-Jones-Plat-Closure, Claim 3.8 and Theorem 3.2; Theorem 1.1 for the trace closure; numbering of the author version [arXiv:quant-ph/0511096](https://arxiv.org/abs/quant-ph/0511096)).
