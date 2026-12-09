# Weekly screening removes 62–66% of infectiousness

This page asks how much of simulated infected individuals' infectiousness weekly or two-weekly screening removes, and whether a more sensitive test changes that share.

Each simulated infected person has a log viral load trajectory from the hinge model, evaluated on integer days, giving daily viral loads $V(t)$ in viral RNA copies per millilitre, and daily infectiousness $F(t)$ proportional to $\log_{10} V(t) - 6$ when $V(t) > 10^6$ and zero otherwise. Screening tests each person every $D$ days on a uniformly random phase, so weekly screening means $D = 7$ and testing every two weeks means $D = 14$. A test is positive when $V(t)$ exceeds the limit of detection $L$, and a positive person isolates. A person not isolated first by a test may self-isolate because of symptoms. The infectiousness removed is the sum of $F$ over the days from isolation on, by screening or self-isolation, as a share of the person's total infectiousness with no screening or self-isolation.

**Theorem.** In simulations with a hinge viral load model, 35% of infected people isolating within 3 days of peak viral load, and limits of detection $10^3$ and $10^5$, weekly screening removed 62–66% of individuals' total infectiousness and testing every two weeks removed 45–47%, with little difference between the two tests.

## Depends on

- [Hinge model of log viral load and the test-detectable window](hinge-model-of-log-viral-load-and-the-test-detectable-window.md)

## Proof depends on

- [Hinge model of log viral load and the test-detectable window](hinge-model-of-log-viral-load-and-the-test-detectable-window.md)

## Proof sketch

With a hinge trajectory, a test whose limit of detection is below the infectiousness threshold detects throughout the infectious window, so frequency and turnaround control when the window is cut, while sensitivity only shifts the first detectable day by a fraction of the rising phase.

## Sources

- D. B. Larremore et al., "Test sensitivity is secondary to frequency and turnaround time for COVID-19 screening", Science Advances 7 (2021), eabd5393, Results, "Impact of repeated population screening on individuals" (Fig. 1C), <https://doi.org/10.1126/sciadv.abd5393>, PMCID: PMC7775777.
