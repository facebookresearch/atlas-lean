# Step of the non-linear Wright–Fisher chain

For $\delta \in [0, 1]$, a map $s$ from
$[0, 1] \times \mathcal P([0, 1])$ to $[0, 1]$ and a probability measure $\nu$ on $[0, 1]$,
`nonlinearStep δ s ν` is the probability measure $\int P_{\delta, s(x, \nu)}(x, \cdot)\, d\nu(x)$,
read as $\nu$ when $x \mapsto s(x, \nu)$ is not measurable.

## Sources

- introduced here, for the law of $Z_{n+1}$ given $\mathrm{Law}(Z_n) = \nu_n$ in the non-linear Wright–Fisher Markov chain of F. Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to non-linear dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026), 1–49, doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read), Section 2.2.3, equation (2.6), $Z_{n+1} \sim P_{\delta, p(Z_n, \nu_n)}(Z_n, \cdot)$, which is defined there for $\delta \in (0, 1)$ and a map $p : [0, 1] \times \mathcal P \to [0, 1]$.
