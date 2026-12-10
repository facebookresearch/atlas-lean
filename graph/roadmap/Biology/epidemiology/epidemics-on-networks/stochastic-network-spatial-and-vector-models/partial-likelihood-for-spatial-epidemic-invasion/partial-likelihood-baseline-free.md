# Partial Likelihood baseline free

Assume distinct onset times, positive populations, positive connection weights $d_{ik}$
for $i \ne k$, a positive baseline, $\varepsilon \in [0, 1]$ and $\rho \ge 0$.
Under the gravity-type invasion hazard, the conditional onset probability is the
candidate's intensity divided by the total intensity of locations still at risk. All
intensities use the event time and the locations infected strictly before that time.
The arbitrary positive common baseline cancels from these probabilities, from their
sum-of-logs partial likelihood, and from its maximization criterion for the four parameters.
For distance connections the exponent is `-gamma`, and positive `gamma` makes the
connection kernel decrease with distance; mobility connections use `gamma`.

Probability normalization is asserted only with positive gravity normalizations and
positive total risk-set hazard. The finite log-likelihood is maximized on `parameterDomain`,
which additionally requires positive probabilities for the observed onsets. These are the
domain conditions needed by the source's divisions and logarithms, not an assumption that
a maximizer exists. In particular, `rho = 0` with an empty initial infected set gives zero
hazard at the first event, so that parameter choice has no finite log-likelihood here.
The displayed real formulas remain totalized outside these domains, including singleton
populations with a zero normalization and zero-hazard events.

## Sources

- V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen, B. T. Grenfell and C. Viboud, "Human mobility and the spatial transmission of influenza in the United States", PLoS Computational Biology 13 (2017), e1005382, Materials and Methods, "Semi-parametric mechanistic model of the infectious process", https://doi.org/10.1371/journal.pcbi.1005382.
