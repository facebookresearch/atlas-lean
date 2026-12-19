# Wright–Fisher kernel

For $\delta, p \in [0, 1]$, `kernel δ p` is the Markov kernel
$P_{\delta,p}$ on $[0, 1]$ that maps $x$ to $p$ times the law of `updateZero δ x U` plus $1 - p$
times the law of `updateOne δ x U`, for $U$ uniform on $[0, 1]$: the kernel `stateKernel` with the
constant reproduction probability $p$.

## Sources

- introduced here, for the Wright–Fisher kernel $P_{\delta,p}$ of F. Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to non-linear dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026), 1–49, doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read), Section 2.2, which is defined there for $\delta, p \in [0, 1]$ by $P_{\delta,p} h(x) = p\,\mathbb E[h(x + (1 - x)\delta U)] + (1 - p)\,\mathbb E[h(x(1 - \delta U))]$ for bounded measurable $h$.
