# The two-state transcription chain

Let $k_0,k_1,d_0$ be positive real numbers and let $v_0\ge 0$. The two-state transcription chain is the continuous-time Markov chain $(J_t,M_t)$, $t\ge 0$, on $\{0,1\}\times\mathbb Z_{\ge 0}$. Here $J_t=0$ means the gene is off, $J_t=1$ means it is on, and $M_t$ counts mRNA molecules. For every integer $m\ge 0$, the nonzero jump rates are specified by

$$\begin{aligned}
(0,m)&\xrightarrow{k_0}(1,m), & (1,m)&\xrightarrow{k_1}(0,m),\\
(1,m)&\xrightarrow{v_0}(1,m+1), & (j,m)&\xrightarrow{d_0m}(j,m-1)\quad(j\in\{0,1\},\ m\ge 1).
\end{aligned}$$

An arrow with rate zero is absent, and all unlisted transitions have rate zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Iyer-Biswas, F. Hayot and C. Jayaprakash, "Stochasticity of gene products from transcriptional pulsing," Phys. Rev. E 79 (2009), 031911; arXiv:0711.1141v1, Results, Eqs. (1)–(3), p. 3.
