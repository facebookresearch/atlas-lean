# Posterior class probabilities (E step)

For mixture weights $\pi_r$, means
$m_r=\delta_k+l_r$ ($l_0=0$) and variances $\nu_r$, the conditional probability that a value $x$
comes from component $r$ is

$$P_r(x)=\frac{\pi_r\,\varphi(x;m_r,\nu_r)}{\sum_{r'}\pi_{r'}\,\varphi(x;m_{r'},\nu_{r'})}.$$

Where the denominator is $0$, Lean's division gives $P_r(x)=0$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, the E step after equation (14).
