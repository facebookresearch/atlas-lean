# Stage-structured Tribolium models

The LPAA model divides the adult stage of the larva–pupa–adult (LPA) model into two. One time step represents two weeks. The state $x=(L,P,A_1,A_2)$ records larvae, pupae, callow adults and mature adults, respectively. The update is

$$F(x)=\big(bA_2e^{-c_1A_2},\ (1-\mu_l)L,\ (1-\mu_p)P,\ A_1e^{-c_2A_2}+(1-\mu_a)A_2\big).$$

Here $b$ is fecundity, $\mu_l,\mu_p,\mu_a$ are larval, pupal and adult mortalities, respectively, and $c_1,c_2$ measure cannibalism by mature adults of eggs and callow adults, respectively. The inherent net reproductive number is

$$R_0=\frac{b(1-\mu_l)(1-\mu_p)}{\mu_a}.$$

For the flour beetle model take $b,c_1,c_2>0$ and $\mu_l,\mu_p,\mu_a\in(0,1)$. The formula for $F$ extends to all real states and parameters. Each result below gives its own parameter range and specifies the states under consideration. Distances are measured in the maximum norm.

- [An invariant box for the LPAA map](lpaa-invariant-box.md)
- [The LPAA extinction threshold](lpaa-extinction-threshold.md)
- [Fixed points of the LPAA map above replacement](lpaa-fixed-points.md)
- [Local stability of the positive LPAA equilibrium](lpaa-local-stability.md)
- [Attraction to the positive LPAA equilibrium](lpaa-global-attraction.md)

## Remarks

The source's claims beyond the statement above. For the parameter slice with $c_2=0$ and $\mu_p=0$, the authors report sustained cycles beyond their stability regions (end of Section 7 and Figure 4). With the other parameters held at their fitted medians, the adult-mortality sweep shows no evidence of chaos in the LPAA simulations, while some mortality values give evidence of chaos in the LPA simulations (Section 8, Figure 8). These are numerical observations.

## Sources

- Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy and Yang Kuang, "Dynamics of an LPAA Model for Tribolium Growth: Insights into Population Chaos", *SIAM Journal on Applied Mathematics* 84 (2024), 2300–2320, <https://doi.org/10.1137/24m1633881>. Preprint version: arXiv:2411.14603 (2024), Section 2 (LPAA model), Lemma 4.1 (invariant region), Theorem 5.1 (extinction equilibrium and $R_0$), Theorem 6.1 (local stability of the positive steady state), Theorem 7.1 (global stability), Section 8 (bifurcations), doi:10.48550/arXiv.2411.14603.
