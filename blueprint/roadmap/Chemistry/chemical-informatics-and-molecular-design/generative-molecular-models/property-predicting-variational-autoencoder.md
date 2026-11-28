# Property-predicting variational autoencoder for molecules

Training a variational autoencoder on molecular strings together with a property predictor on its latent code is the design proposal that made molecular search continuous. The objective below renders the source's joint-training contract with each of its terms defined; the source states that contract in words and prints no combined loss.

Let molecules be strings $x$ over a finite alphabet, so that a decoder $p_{\theta}(x \mid z)$ is a probability mass function on strings for each $z \in \mathbb{R}^{d}$. Let the prior $p(z)$ and the encoder $q_{\phi}(z \mid x)$ be probability densities on $\mathbb{R}^{d}$ with respect to Lebesgue measure, with $q_{\phi}(\cdot \mid x)$ absolutely continuous with respect to $p$, and let $f_{\psi} \colon \mathbb{R}^{d} \to \mathbb{R}^{p}$ predict $p$ target properties. The evidence lower bound at $x$ is the integral

$$
\mathcal{L}(\theta, \phi; x) = \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log p_{\theta}(x \mid z)\, \mathrm{d}z \; - \; \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log \frac{q_{\phi}(z \mid x)}{p(z)}\, \mathrm{d}z ,
$$

assumed to exist and be finite, and write its two parts as

$$
\mathcal{E}(\theta, \phi; x) = \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log p_{\theta}(x \mid z)\, \mathrm{d}z ,
\qquad
\mathcal{K}(\phi; x) = \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log \frac{q_{\phi}(z \mid x)}{p(z)}\, \mathrm{d}z ,
$$

so that $\mathcal{L} = \mathcal{E} - \mathcal{K}$. Encoder, decoder and predictor are trained jointly, the regression error of the predictor entering the loss beside the variational objective, and the source reports annealing both the variational and property terms. With a training distribution $\mathcal{D}$ over labelled molecules $(x,y)$, a regression error $R \colon \mathbb{R}^{p} \times \mathbb{R}^{p} \to [0,\infty)$, a code $\zeta_{\phi}(x) \in \mathbb{R}^{d}$ the predictor reads, and weights $\beta, \gamma \ge 0$ held fixed within a training stage, one stage minimizes

$$
\min_{\theta, \phi, \psi} \; \mathbb{E}_{(x,y) \sim \mathcal{D}}\Big[ -\mathcal{E}(\theta, \phi; x) + \beta\, \mathcal{K}(\phi; x) + \gamma \, R\big( f_{\psi}(\zeta_{\phi}(x)),\, y \big) \Big] ,
$$

assumed integrable over $\mathcal{D}$. The two weights let this rendering represent annealing of both terms; $\beta = 1$, $\gamma = 0$ is the plain variational objective $-\mathcal{L}$. The source describes sigmoid annealing of the variational loss after 29 epochs and annealing of the property loss at the same time, but does not provide this combined display or explicit schedule functions for its weights $\beta$ and $\gamma$. The display is this page's rendering, with those functions left unspecified.

Scope. The source reports latent-space design by fitting a separate Gaussian-process surrogate on encoded training molecules and optimizing that surrogate, not by gradient ascent on the jointly trained predictor. The squared error at the encoder mean with constant weights, used below, is one instance of $R$, $\zeta_{\phi}$, $\beta$ and $\gamma$; neither it nor the finiteness of the encoder mean is required of the general display. Nothing here implies that a neighbourhood of a code decodes to related molecules, which is an empirical property of a trained model, and with an unconstrained string representation decoded strings need not parse at all, which the source handles by a validity filter. A deterministic encoder is not a boundary case of the display: a point mass against an atomless prior is not absolutely continuous and the second integral is not finite, so dropping the variational setup gives a different model, an autoencoder with a regression head, rather than a limit of this one. Setting $\gamma = 0$ removes the property loss; also setting $\beta = 1$ recovers the plain variational objective.

The bound is written out above because it is the continuous-latent one, over a latent space with a base measure, rather than the finite-latent bound of a discrete model.

## Depends on

None.

## Proof depends on

None.

## Expansion

One instance of the objective takes the squared error $R(\hat{y}, y) = \|\hat{y} - y\|^{2}$, the encoder mean $\zeta_{\phi}(x) = \mu_{\phi}(x) = \int_{\mathbb{R}^{d}} z\, q_{\phi}(z \mid x)\, \mathrm{d}z$, assumed finite, as the code the predictor reads, and the fixed weights $\beta = 1$ and $\gamma > 0$ in place of the two schedules; with those choices the stage objective is the expectation of $-\mathcal{L}(\theta,\phi;x) + \gamma\|f_{\psi}(\mu_{\phi}(x)) - y\|^{2}$, a single stage at full variational weight rather than the reported annealing. A canonical continuous-latent evidence lower bound, together with the encoder, decoder and reparameterization, is the prerequisite this construction takes once it is available. A formal development fixes the latent dimension, the measures and densities named above, defines $\mathcal{L}$ by the displayed integrals with their finiteness hypotheses, and defines the objective as the $\mathcal{D}$-expectation of the displayed integrand. Worth recording are the hypotheses that make each term meaningful: absolute continuity of the encoder with respect to the prior for the second integral, finiteness of the encoder mean for the mean-based squared-error instance, and integrability over $\mathcal{D}$ for the objective. The surrogate-based design loop of the source is a separate object and belongs on its own page if it is stated.

## Context

Graduate. The model of Gómez-Bombarelli, Wei, Duvenaud, Hernández-Lobato, Sánchez-Lengeling, Sheberla, Aguilera-Iparraguirre, Hirzel, Adams and Aspuru-Guzik that opened continuous-space inverse design; the validity problem it filters around is what the SELFIES chapter of this roadmap addresses at the representation level.

## Sources

- Rafael Gómez-Bombarelli, Jennifer N. Wei, David Duvenaud, José Miguel Hernández-Lobato, Benjamín Sánchez-Lengeling, Dennis Sheberla, Jorge Aguilera-Iparraguirre, Timothy D. Hirzel, Ryan P. Adams and Alán Aspuru-Guzik, *Automatic Chemical Design Using a Data-Driven Continuous Representation of Molecules*, ACS Central Science 4 (2018) 268–276: the joint objective is the paper's “We trained the autoencoder jointly on a property prediction task; we added a multilayer perceptron that predicts property values from the continuous representation generated by the encoder and included the regression error in our loss function” (Introduction), with “The variational loss was annealed according to sigmoid schedule after 29 epochs” and “The property prediction loss was annealed in at the same time as the variational loss” (Methods), which is why the two terms carry separate weights above, and the design loop is the section on optimization of molecules via properties, which fits a separate Gaussian-process surrogate. DOI [10.1021/acscentsci.7b00572](https://doi.org/10.1021/acscentsci.7b00572), arXiv:[1610.02415v3](https://arxiv.org/abs/1610.02415v3).
- Diederik P. Kingma and Max Welling, *Auto-Encoding Variational Bayes*, International Conference on Learning Representations 2014, Section 2.2, for the continuous variational lower bound written above. arXiv:[1312.6114v11](https://arxiv.org/abs/1312.6114v11).
