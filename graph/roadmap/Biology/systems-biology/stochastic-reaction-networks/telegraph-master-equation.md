# Master equation for the two-state transcription chain

For the two-state transcription chain, let $p_j(m,t)=\Pr(J_t=j,M_t=m)$ for $j\in\{0,1\}$, integers $m\ge 0$, and $t\ge 0$. Set $p_1(-1,t)=0$. For every integer $m\ge 0$ and $t>0$, its joint probabilities satisfy the forward equations

$$\begin{aligned}
\partial_t p_0(m,t)&=-k_0p_0(m,t)+k_1p_1(m,t)+d_0\bigl((m+1)p_0(m+1,t)-mp_0(m,t)\bigr),\\
\partial_t p_1(m,t)&=k_0p_0(m,t)-k_1p_1(m,t)+d_0\bigl((m+1)p_1(m+1,t)-mp_1(m,t)\bigr)\\
&\quad+v_0\bigl(p_1(m-1,t)-p_1(m,t)\bigr).
\end{aligned}$$

## Depends on

- [The two-state transcription chain](telegraph-transcription-chain.md)

## Proof depends on

None.

## Sources

- S. Iyer-Biswas, F. Hayot and C. Jayaprakash, "Stochasticity of gene products from transcriptional pulsing," Phys. Rev. E 79 (2009), 031911; arXiv:0711.1141v1, Supplementary Section A, Eqs. (1)–(2), p. 1.
