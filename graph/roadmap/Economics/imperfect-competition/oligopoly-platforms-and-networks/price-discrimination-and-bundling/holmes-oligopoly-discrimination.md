# Holmes output effect of oligopoly discrimination

Holmes extends the monopoly analysis of third-degree discrimination to symmetric duopoly. Beyond demand curvature, an elasticity-ratio effect appears; with linear demands it alone decides whether discrimination raises total output.

**Setting.** Two symmetric firms with constant marginal cost $c\ge 0$ sell in markets $m=1,2$. In market $m$ a firm charging $p_i$ against rival price $p_j$ sells

$$
q_m(p_i,p_j)=a_m-b_mp_i+d_mp_j,\qquad a_m>0,\quad b_m>d_m\ge 0,
$$

and all prices considered lie in the region where every quantity is positive and every price exceeds $c$. The *elasticity ratio* in market $m$ is industry elasticity over firm elasticity at symmetric prices, $\eta_m=(b_m-d_m)/b_m\in(0,1]$. Let $p^0$ be the symmetric uniform-price equilibrium and $p_1,p_2$ the symmetric discriminatory equilibrium prices, with $p_1\ne p_2$; the *strong* market is the one with the higher discriminatory price.

**Theorem (Holmes 1989, linear case).** Discrimination strictly raises total output if and only if the elasticity ratio is strictly smaller in the strong market than in the weak market; it leaves output unchanged if the ratios are equal.

**Proof.** Let $s_m=2b_m-d_m>0$ and $k_m=b_m-d_m>0$. The discriminatory first-order condition in market $m$ is $a_m+cb_m-s_mp_m=0$, and the uniform one is $\sum_m(a_m+cb_m-s_mp^0)=0$, so $s_1(p_1-p^0)=-s_2(p_2-p^0)=:D$. Symmetric output per firm is $a_m-k_mp$, so the change in this firm's combined output over both markets (half the industry-wide change) is

$$
-\sum_mk_m(p_m-p^0)=-D\Big(\frac{k_1}{s_1}-\frac{k_2}{s_2}\Big).
$$

If market 1 is strong, then $p_1>p^0$ and $D>0$. Since $k_m/s_m=\eta_m/(1+\eta_m)$ is strictly increasing in $\eta_m$, output rises iff $\eta_1<\eta_2$. With $d_m=0$ this recovers the monopoly result that linear demands leave output unchanged.

## Depends on

None.

## Proof depends on

None.

## Sources

- Holmes (1989), The Effects of Third-Degree Price Discrimination in Oligopoly, American Economic Review 79(1).
- [Corts (1998), Third-Degree Price Discrimination in Oligopoly: All-Out Competition and Strategic Commitment, RAND Journal of Economics 29](https://doi.org/10.2307/2555890)
