# Detection and guessing in old–new recognition memory

In a symmetric two-high-threshold model, an item is either recognized as old or new, or its status is unknown and the observer guesses. The model separates the chance of detection from a tendency to answer “old.”

Let $D\in[0,1]$ and let $g, H, F \in \mathbb{R}$ satisfy the two-high-threshold branch equations

$$
H=D+(1-D)g,\qquad F=(1-D)g.
$$

In the probabilistic model where $g\in[0,1]$ is the conditional probability of answering “old” when detection fails, $D$ is the common detection probability for studied and unstudied items, and $H, F$ are the hit and false-alarm probabilities obtained by conditioning on detection. Algebraically for any real $g$, the equations imply $D=H-F$ and $H \ge F$; if $D<1$, then $g=F/(1-D)$; and if $D=1$, then $(H,F)=(1,0)$ and every admissible guessing probability $g' \in [0, 1]$ satisfies the same branch equations, so $g$ is not identifiable. Rates with $H<F$ are outside this model at the population level. These identities rely on equal detection probabilities for the two item types and do not hold for an arbitrary recognition model.

## Sources

- H. Hill and S. Windmann, [“Examining Event-Related Potential (ERP) Correlates of Decision Bias in Recognition Memory Judgments”](https://doi.org/10.1371/journal.pone.0106411), *PLoS ONE* 9(9) (2014), e106411, [Fig. 1](https://doi.org/10.1371/journal.pone.0106411.g001), two-high-threshold branch equations [1]–[2] and their inversion.

The source takes $g \in [0, 1]$ as a conditional guessing probability; the real-valued algebraic extension for arbitrary $g \in \mathbb{R}$ is derived here.
