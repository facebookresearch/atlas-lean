# Random-grid rounding

For width $w>0$, offset $u$ and real input $x$, let
$k=\lfloor(x-u)/w\rfloor$. The cell containing $x$ is $[u+kw,u+(k+1)w)$; rounding returns
its midpoint $u+(k+1/2)w$.

## Sources

- introduced here for the midpoint output in R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), arXiv:2201.08430v2, Algorithm 1 (p. 6). Its grid regions $[\alpha_{\rm off}+i\alpha,\alpha_{\rm off}+(i+1)\alpha)$ are clipped to $[0,1]$, with offset $\alpha_{\rm off}$ uniform on $[0,\alpha]$.
