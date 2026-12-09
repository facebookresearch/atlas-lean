# Frequency and turnaround outweigh sensitivity

This page asks which feature of a screening programme, its testing frequency, its turnaround time or its test's analytical sensitivity, matters most for controlling an epidemic in simulated populations.

Each simulated infected person has a log viral load trajectory from the hinge model, giving daily viral loads $V(t)$ in viral RNA copies per millilitre. Screening tests each person every $D$ days on a uniformly random phase; a test on day $t$ is positive when $V(t)$ exceeds the limit of detection $L$, and a positive test on day $t$ leads to isolation on day $t + T$, where $T$ is the sample-to-answer turnaround time. A lower $L$ means higher analytical sensitivity. The population models are a fully mixed model of 20,000 people with about one imported infection per day and an agent-based model of New York City started from 100 cases. $R$ is the reproduction number under screening, estimated from the simulations, and the outbreak size is the total number of infections.

**Theorem.** With a hinge viral load model and limits of detection $10^3$ and $10^5$, in population models, faster turnaround and more frequent testing reduced $R$ and outbreak size far more than higher analytical sensitivity.

## Depends on

- [Hinge model of log viral load and the test-detectable window](hinge-model-of-log-viral-load-and-the-test-detectable-window.md)

## Proof depends on

- [Hinge model of log viral load and the test-detectable window](hinge-model-of-log-viral-load-and-the-test-detectable-window.md)

## Proof sketch

With a hinge trajectory, a test whose limit of detection is below the infectiousness threshold detects throughout the infectious window, so frequency and turnaround control when the window is cut, while sensitivity only shifts the first detectable day by a fraction of the rising phase.

## Sources

- D. B. Larremore et al., "Test sensitivity is secondary to frequency and turnaround time for COVID-19 screening", Science Advances 7 (2021), eabd5393, Results, "Impact of repeated screening on a population" (Fig. 2) and "Impact of delayed test results" (Fig. 5), <https://doi.org/10.1126/sciadv.abd5393>, PMCID: PMC7775777.
