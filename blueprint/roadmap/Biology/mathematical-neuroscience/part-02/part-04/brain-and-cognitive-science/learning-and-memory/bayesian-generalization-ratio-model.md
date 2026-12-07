# Bayesian generalization as Tversky's ratio model

Generalizing from one object to another need not be symmetric. In a Bayesian model of concept learning, features shared with the example carry a different weight from features of the new object alone.

**Setting.** Work in the setting of the [Bayesian generalization function](bayesian-generalization-function.md) with a single example $x$, and use the likelihood factor $L_h$ for the observed example and write $w(h) = L_h p(h)$ for the weight of hypothesis $h$. Identify each hypothesis $h$ with a feature: an object has feature $h$ if and only if it belongs to $h$. The feature set of an object $z$ is then $Z = \{h \in \mathcal{H} : z \in h\}$. Let $f$ be the additive measure on sets of features with $f(\{h\}) = w(h)$, so $f(G) = \sum_{h \in G} w(h)$. For constants $\alpha, \beta \ge 0$, Tversky's ratio model is

$$
S(y, x) = \frac{f(Y \cap X)}{f(Y \cap X) + \alpha f(Y - X) + \beta f(X - Y)}.
$$

**Theorem (Tenenbaum and Griffiths 2001).** Suppose $f(Y \cap X) > 0$. Then

$$
p(y \in C \mid x) = \frac{1}{1 + \dfrac{\sum_{h:\ x \in h,\ y \notin h} w(h)}{\sum_{h:\ x \in h,\ y \in h} w(h)}},
$$

and the right-hand side equals the ratio model $S(y, x)$ with $\alpha = 0$ and $\beta = 1$.

## Proof

Hypotheses with $x \notin h$ have $w(h) = 0$ under weak and strong sampling alike. By the definition of the generalization function, $p(y \in C \mid x)$ is the total weight of hypotheses containing both $x$ and $y$ divided by the total weight of hypotheses containing $x$. Split the denominator into hypotheses that contain $y$ and those that do not, then divide numerator and denominator by the first part; this gives the displayed formula. Under the feature identification, $X \cap Y$ is the set of hypotheses containing both $x$ and $y$, and $X - Y$ the set containing $x$ but not $y$. So the two sums are $f(Y \cap X)$ and $f(X - Y)$, and the formula equals $f(Y \cap X) / (f(Y \cap X) + f(X - Y))$, which is $S(y, x)$ at $\alpha = 0$, $\beta = 1$.

## Worked example

Let $\mathcal{H} = \{h_1, h_2, h_3\}$ with $h_1 = \{1, 2\}$, $h_2 = \{1, 3\}$, $h_3 = \{1, 2, 3, 4\}$, equal priors and weak sampling, so each $w(h) = 1/3$ for hypotheses containing the example.

- From $x = 1$ to $y = 2$: common features $\{h_1, h_3\}$ have weight $2/3$, and the distinctive feature of $x$, $h_2$, has weight $1/3$. So $p(2 \in C \mid 1) = 1/(1 + 1/2) = 2/3$.
- From $x = 2$ to $y = 1$: both hypotheses containing $2$ also contain $1$, so $f(X - Y) = 0$ and $p(1 \in C \mid 2) = 1$.

Generalization depends on the distinctive features of the example but not on those of the new object, so it can be asymmetric.

## Depends on

- [Bayesian generalization function](bayesian-generalization-function.md)

## Proof depends on

- [Bayesian generalization function](bayesian-generalization-function.md)

## Sources

- J. B. Tenenbaum and T. L. Griffiths, "Generalization, similarity, and Bayesian inference", *Behavioral and Brain Sciences* 24(4) (2001), 629–640. Section 4.1.1 ("The syntax of similarity"): contrast model, Eq. (9); ratio model, Eq. (10); the generalization function rewritten in terms of $p(h, x) = p(x \mid h)\,p(h)$, Eq. (11), stated as mathematically equivalent to Eq. (1); and the statement that, identifying each feature with a hypothesized subset and taking $f$ additive, Eq. (11) corresponds formally to the ratio model with $\alpha = 0$, $\beta = 1$. The asymmetry remark is also from Section 4.1.1. The worked example is an illustration.
- A. Tversky, "Features of similarity", *Psychological Review* 84 (1977), 327–352: origin of the contrast and ratio models, as cited by Tenenbaum and Griffiths.

- [Source text or publication record](https://pubmed.ncbi.nlm.nih.gov/12048947/).
