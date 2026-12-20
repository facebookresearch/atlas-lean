# Set-identified models and the multiple-prior class of a reduced-form prior

Let $(\mathcal{Y}, \mathfrak{Y})$ and $(\Theta, \mathfrak{A})$ be standard Borel spaces of samples and of structural parameters, with $\Theta \subseteq \mathbb{R}^d$, $d < \infty$. For every $\theta \in \Theta$ the distribution of the sample $Y$ has a density $p(y \mid \theta)$ with respect to a fixed $\sigma$-finite measure on $\mathcal{Y}$. Let $g : (\Theta, \mathfrak{A}) \to (\Phi, \mathfrak{B})$ be a measurable *reduced-form map*: $g(\theta) = g(\theta')$ if and only if $p(y \mid \theta) = p(y \mid \theta')$ for every $y \in \mathcal{Y}$. Assume there is a $\mathfrak{B}$-measurable $\hat p(y \mid \cdot)$ with $p(y \mid \theta) = \hat p(y \mid g(\theta))$ for all $y$ and $\theta$. Let $h : (\Theta, \mathfrak{A}) \to (H, \mathfrak{D})$, with $H \subseteq \mathbb{R}^k$, $k < \infty$, give the parameter of interest $\eta = h(\theta)$.

- **Identified sets.** The identified set of $\theta$ at $\phi \in \Phi$ is $IS_\theta(\phi) = \{\theta \in \Theta : g(\theta) = \phi\}$, and the identified set of $\eta$ is $IS_\eta(\phi) = \{h(\theta) : \theta \in IS_\theta(\phi)\}$. For $B \in \mathfrak{B}$ write $IS_\theta(B) = g^{-1}(B)$. The parameter $\eta$ is *point-identified* at $\phi$ if $IS_\eta(\phi)$ is a singleton and *set-identified* otherwise.
- **Reduced-form prior and conditional priors.** A prior $\pi_\theta$ on $\Theta$ induces the prior $\pi_\phi(B) = \pi_\theta(IS_\theta(B))$, $B \in \mathfrak{B}$, of $\phi = g(\theta)$. A *conditional prior* $\pi_{\theta \mid \phi}$ is a regular conditional distribution of $\theta$ given $\phi$, defined through conditional expectation given $\phi$; versions that agree $\pi_\phi$-almost surely are identified. When $0 < \int_\Phi \hat p(Y \mid \phi)\, d\pi_\phi(\phi) < \infty$, the posterior $\pi_{\phi \mid Y}$ of $\phi$ is the probability measure with density

    $$
    \hat p(Y \mid \phi) / \int_\Phi \hat p(Y \mid \phi')\, d\pi_\phi(\phi')
    $$

    with respect to $\pi_\phi$.

- **Multiple-prior class.** Assume $g(\Theta) \in \mathfrak{B}$ (the image of a measurable map need not be measurable; the source writes $\pi_\phi(g(\Theta)) = 1$). Given a single prior $\pi_\phi$ on $(\Phi, \mathfrak{B})$ with $\pi_\phi(g(\Theta)) = 1$, the class of conditional priors is

    $$
    \Pi_{\theta \mid \phi} = \bigl\{\pi_{\theta \mid \phi} : \pi_{\theta \mid \phi}(IS_\theta(\phi)) = 1 \ \text{ for } \pi_\phi\text{-almost every } \phi\bigr\}.
    $$

- **Posterior class and lower and upper probabilities.** The class of posteriors of $\eta$ is

    $$
    \Pi_{\eta \mid Y} = \Bigl\{ D \mapsto \int_\Phi \pi_{\theta \mid \phi}\bigl(h(\theta) \in D\bigr)\, d\pi_{\phi \mid Y}(\phi) \ :\ \pi_{\theta \mid \phi} \in \Pi_{\theta \mid \phi} \Bigr\},
    $$

    and the *posterior lower and upper probabilities* of $D \in \mathfrak{D}$ are

    $$
    \pi_{\eta \mid Y *}(D) = \inf_{\pi_{\eta \mid Y} \in \Pi_{\eta \mid Y}} \pi_{\eta \mid Y}(D), \qquad \pi^*_{\eta \mid Y}(D) = \sup_{\pi_{\eta \mid Y} \in \Pi_{\eta \mid Y}} \pi_{\eta \mid Y}(D).
    $$

Since every member of $\Pi_{\eta \mid Y}$ is a probability measure on $H$, $\pi_{\eta \mid Y *}(D) = 1 - \pi^*_{\eta \mid Y}(H \setminus D)$.

## Depends on

- [Regular conditional distribution](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

None: this page defines objects; the conjugacy identity is the one-line argument given on the page.

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>: Section 2.1 with Definition 1 and footnote 3, Section 2.2 with equations (2.1)–(2.2), footnote 4 and Definition 2, and Section 2.3 with equation (2.4).
