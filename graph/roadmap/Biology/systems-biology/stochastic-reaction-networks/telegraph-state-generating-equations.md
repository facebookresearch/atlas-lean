# State-resolved generating-function equations for the transcription chain

For the two-state transcription chain, use dimensionless time $\tau=d_0t$ and set $a=k_0/d_0$, $b=k_1/d_0$, and $s=v_0/d_0$. For $j\in\{0,1\}$ define $G_j(z,\tau)=\sum_{m=0}^{\infty}z^m\Pr(J_{\tau/d_0}=j,M_{\tau/d_0}=m)$. For real $0<z<1$ and $\tau>0$, these functions satisfy

$$\begin{aligned}
\partial_\tau G_0&=-aG_0+bG_1+(1-z)\partial_zG_0,\\
\partial_\tau G_1&=aG_0-bG_1+(1-z)\partial_zG_1-s(1-z)G_1.
\end{aligned}$$

## Depends on

- [The two-state transcription chain](telegraph-transcription-chain.md)

## Proof depends on

- [Master equation for the two-state transcription chain](telegraph-master-equation.md)

## Sources

- S. Iyer-Biswas, F. Hayot and C. Jayaprakash, "Stochasticity of gene products from transcriptional pulsing," Phys. Rev. E 79 (2009), 031911; arXiv:0711.1141v1, Supplementary Section A, Eqs. (3)–(4), p. 1.
