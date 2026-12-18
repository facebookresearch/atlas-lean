# Reduction of the stationary transcription equation to Kummer’s equation

Assume $v_0>0$ and take a stationary law of the two-state transcription chain, so that $p_j(m)=\Pr(J_t=j,M_t=m)$ is independent of $t$ for $j\in\{0,1\}$ and every integer $m\ge 0$. Put $a=k_0/d_0$, $b=k_1/d_0$, and $s=v_0/d_0$. With $u=s(1-z)$, write the marginal generating function in the new variable as $H(u)=\sum_{m=0}^{\infty}(1-u/s)^m(p_0(m)+p_1(m))$. Then $F(u)=e^uH(u)$ satisfies Kummer’s equation on $0<u<s$:

$$uF''(u)+(a+b-u)F'(u)-bF(u)=0,$$

where primes denote derivatives with respect to $u$.

## Depends on

- [The two-state transcription chain](telegraph-transcription-chain.md)

## Proof depends on

- [State-resolved generating-function equations for the transcription chain](telegraph-state-generating-equations.md)

## Sources

- S. Iyer-Biswas, F. Hayot and C. Jayaprakash, "Stochasticity of gene products from transcriptional pulsing," Phys. Rev. E 79 (2009), 031911; arXiv:0711.1141v1, Supplementary Section A, Eqs. (5)–(7) and the scalar equation and substitution preceding Eq. (10), pp. 1–2.
