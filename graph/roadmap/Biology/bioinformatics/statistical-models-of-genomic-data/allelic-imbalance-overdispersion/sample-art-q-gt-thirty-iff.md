# When the sample ArtQ score exceeds 30

Among $n$ eligible base calls at reference $C/G$ sites in a sample, let $c$ count alternate calls in the artifact orientation and $m$ count those with the same substitution in the opposite orientation. All three counts are nonnegative integers. The denominator $n$ includes reference calls as well. If other errors contribute equally to both orientations, their contributions [cancel in the difference](artifact-rate-add-background.md).

Suppose $m < c$ and $c + m \le n$. The estimated excess error rate is then positive, and the sample has a real **ArtQ** score on the Phred scale:

$$\mathrm{ArtQ} = -10\log_{10}\!\left(\frac{c-m}{n}\right).$$

A score above $30$ exists if and only if

$$1000(c-m) < n.$$

Thus the [rate must be strictly below one in a thousand](thirty-lt-art-q-iff.md). Equality gives a score of exactly $30$. The sample score is undefined for nonpositive excess or inconsistent counts ($c + m > n$), including the case of zero depth.
