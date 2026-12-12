# Wright–Fisher kernel with a state-dependent reproduction probability

For
$\delta \in [0, 1]$ and a measurable $q : [0, 1] \to [0, 1]$, `stateKernel δ q hq` is the Markov
kernel on $[0, 1]$ that maps $x$ to $q(x)$ times the law of `updateZero δ x U` plus $1 - q(x)$ times
the law of `updateOne δ x U`, for $U$ uniform on $[0, 1]$.

## Sources

- introduced here, for the kernel $x \mapsto P_{\delta, p(x)}(x, \cdot)$ of the chain $Z^{(\delta,p)}$ of F. Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to non-linear dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026), 1–49, doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read), Section 2.2.2, which is defined there for $\delta \in (0, 1]$ and $p : [0, 1] \to [0, 1]$.
