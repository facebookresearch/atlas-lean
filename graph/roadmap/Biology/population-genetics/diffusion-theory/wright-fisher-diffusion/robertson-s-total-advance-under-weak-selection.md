# Robertson's limit of artificial selection

In Robertson's additive diploid diffusion model, fix an effective population size $N>0$ and an initial frequency $0<q<1$ for the favoured allele. Write $1-s/2$, $1$ and $1+s/2$ for the relative fitnesses of the unfavoured homozygote, heterozygote and favoured homozygote, respectively and $s>0$. The [fixation probability](kimura-fixation.md) is $u_{Ns}(q)$, including $u_0(q)=q$. The predicted total change in frequency is $u_{Ns}(q)-q$. The first-order first-generation change in this model is $d_1(s)=s q(1-q)/2$.

As $s\to0^+$ with $N$ and $q$ fixed,

$$\lim_{s\to0^+}\frac{u_{Ns}(q)-q}{d_1(s)}=2N.$$

This compares first-order changes, not an exact multiplier at nonzero selection strength.

## Remarks

The source's claims beyond the statement above. Robertson's summary states: "For low values of $N\bar\imath$, the total advance by selection is, for additive genes, $2N$ times the gain in the first generation but may be much greater than this for recessives, particularly if their initial frequency is low." (Summary, item (3)), where $\bar\imath$ is the selection differential in standard deviations of individual selection on a quantitative character.

## Depends on

- [Kimura's fixation probability](kimura-fixation.md)

- [Weak-selection expansion of Kimura's fixation probability](weak-selection-expansion-of-kimura-s-fixation-probability.md)

## Proof depends on

None.

## Sources

- A. Robertson, "A theory of limits in artificial selection", *Proceedings of the Royal Society of London. Series B, Biological Sciences* 153 (1960), 234, <https://doi.org/10.1098/rspb.1960.0099>, pp. 236–237, equations (3)–(5) and the prose immediately after (5); Summary item (3) for the remarks. The limit expresses the first-order comparison there.
- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section IX.9, p. 449, "Genetic drift" (Robertson (1960) applied Kimura's fixation probabilities to predict the limiting phenotype under selection).
