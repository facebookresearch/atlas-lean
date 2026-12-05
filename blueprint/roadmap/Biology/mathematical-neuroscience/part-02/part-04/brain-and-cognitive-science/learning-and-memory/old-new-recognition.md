# Detection and guessing in old–new recognition memory

In a symmetric two-high-threshold model, an item is either recognized as old or new, or its status is unknown and the observer guesses. The model separates the chance of detection from a tendency to answer “old.”

Let $D\in[0,1]$ be the probability of correctly detecting an item's status, assumed the same for studied and unstudied items. Detection produces the correct answer without guessing. If detection fails, let $g\in[0,1]$ be the probability of answering “old,” independent of the true status. Let $H$ be the probability of answering “old” to a studied item and $F$ that of answering “old” to a new item. Conditioning on detection gives

$$
H=D+(1-D)g,\qquad F=(1-D)g.
$$

Consequently $D=H-F$. If $D<1$, then $g=F/(1-D)$; if $D=1$, the pair $(H,F)=(1,0)$ contains no information about $g$. Rates with $H<F$ are outside this model at the population level. These identities rely on equal detection probabilities for the two item types and do not hold for an arbitrary recognition model.

**Example.** For $H=0.8$ and $F=0.2$, the inferred detection probability is $0.6$ and the guessing probability is $0.5$. Changing $g$ to $0.75$ while leaving $D$ fixed gives $H=0.9$ and $F=0.3$: more hits but no improvement in detection. The [continuous Gaussian observer](../perception/yes-no-sensitivity-and-bias.md) instead assigns the same rates a sensitivity of $\Phi^{-1}(0.8)-\Phi^{-1}(0.2)\approx 1.683$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Hill and S. Windmann, [“Examining Event-Related Potential (ERP) Correlates of Decision Bias in Recognition Memory Judgments”](https://doi.org/10.1371/journal.pone.0106411), *PLoS ONE* 9(9) (2014), e106411, [Fig. 1](https://doi.org/10.1371/journal.pone.0106411.g001), two-high-threshold branch equations [1]–[2] and their inversion.
