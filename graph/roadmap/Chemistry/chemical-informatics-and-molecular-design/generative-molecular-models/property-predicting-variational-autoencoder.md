# Property-predicting variational autoencoder for molecules

Training a variational autoencoder on molecular strings together with a property predictor on its latent code is the design proposal that made molecular search continuous. The page states that model: the encoder, the decoder, the predictor on the latent code, and the joint fit in which the predictor's regression error is trained alongside the variational terms.

Let molecules be strings $x$ over a finite alphabet. The model fixes a latent space $\mathbb{R}^{d}$ with a prior density $p(z)$ with respect to Lebesgue measure, an encoder $q_{\phi}(z \mid x)$, a density on $\mathbb{R}^{d}$ absolutely continuous with respect to $p$, and a decoder $p_{\theta}(x \mid z)$, a probability mass function on strings for each $z$. Three further objects are parameters of the model interface rather than fixed choices: the *code* $\zeta_{\phi}(x) \in \mathbb{R}^{d}$ the predictor reads off the encoder, a multilayer perceptron $f_{\psi} \colon \mathbb{R}^{d} \to \mathbb{R}^{p}$ into the property target space, and a regression loss $R \colon \mathbb{R}^{p} \times \mathbb{R}^{p} \to [0,\infty)$ on labelled property values. The variational part is measured by the evidence lower bound at $x$,

$$
\mathcal{L}(\theta, \phi; x) = \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log p_{\theta}(x \mid z)\, \mathrm{d}z \; - \; \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log \frac{q_{\phi}(z \mid x)}{p(z)}\, \mathrm{d}z ,
$$

assumed to exist and be finite, whose two parts

$$
\mathcal{E}(\theta, \phi; x) = \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log p_{\theta}(x \mid z)\, \mathrm{d}z ,
\qquad
\mathcal{K}(\phi; x) = \int_{\mathbb{R}^{d}} q_{\phi}(z \mid x) \log \frac{q_{\phi}(z \mid x)}{p(z)}\, \mathrm{d}z ,
$$

satisfy $\mathcal{L} = \mathcal{E} - \mathcal{K}$; the bound is the standard continuous-latent one and is used here as notation for the two variational terms.

**The model and its joint fit.** On a training distribution $\mathcal{D}$ over labelled molecules $(x, y)$, the three parameter blocks $\theta, \phi, \psi$ are fitted together: the reconstruction and divergence terms of the bound and the predictor's regression error $R(f_{\psi}(\zeta_{\phi}(x)), y)$ enter one training objective, so the encoder is pressed both to support reconstruction and to carry property information into the code. That is the model the source describes, and it describes it in words: it reports adding a multilayer perceptron that predicts property values from the representation the encoder produces and including the regression error in the loss, and it reports the schedule used, the variational loss annealed in by a sigmoid schedule after 29 epochs and the property loss annealed in at the same time. It prints no combined loss, so no weighting is asserted here; a written-out objective, with the weights such a schedule needs, is a modelling choice and is given in the expansion.

Scope. The source reports latent-space design by fitting a separate Gaussian-process surrogate on encoded training molecules and optimizing that surrogate, not by gradient ascent on the jointly trained predictor. The squared error read at the encoder mean, used in the expansion, is one instance of $R$ and $\zeta_{\phi}$, and the finiteness of the encoder mean is required by that instance alone, not by the model interface. Nothing here implies that a neighbourhood of a code decodes to related molecules, which is an empirical property of a trained model, and with an unconstrained string representation decoded strings need not parse at all, which the source handles by a validity filter. A deterministic encoder is not a boundary case of this model: a point mass against an atomless prior is not absolutely continuous and the divergence term is not finite, so dropping the variational setup gives a different model, an autoencoder with a regression head, rather than a limit of this one.

The bound is written out above because it is the continuous-latent one, over a latent space with a base measure, rather than the finite-latent bound of a discrete model.

## Depends on

None.

## Proof depends on

None.

## Expansion

**A stage loss, as a modelling choice.** Turning the joint fit into a formula needs weights the sources do not print. Taking a divergence weight $\beta \ge 0$ and a property weight $\gamma \ge 0$, both held fixed within a training stage, one stage minimizes

$$
\min_{\theta, \phi, \psi} \; \mathbb{E}_{(x,y) \sim \mathcal{D}}\Big[ -\mathcal{E}(\theta, \phi; x) + \beta\, \mathcal{K}(\phi; x) + \gamma \, R\big( f_{\psi}(\zeta_{\phi}(x)),\, y \big) \Big] ,
$$

assumed integrable over $\mathcal{D}$. The weight $\beta$ multiplies the divergence term only, never the whole negative bound, and $\gamma$ the property term only; $\beta = 1$ with $\gamma = 0$ is exactly the negative evidence lower bound $-\mathcal{L}$, and $\gamma = 0$ alone drops the property loss. This display is a modelling choice of this page, a device for one stage of a schedule, and neither it nor any particular schedule for $\beta$ and $\gamma$ is attributed to the source.

One instance of it takes the squared error $R(\hat{y}, y) = \|\hat{y} - y\|^{2}$ and the encoder mean $\zeta_{\phi}(x) = \mu_{\phi}(x) = \int_{\mathbb{R}^{d}} z\, q_{\phi}(z \mid x)\, \mathrm{d}z$, assumed finite, as the code the predictor reads; with $\beta = 1$ and $\gamma > 0$ the stage objective is the expectation of $-\mathcal{L}(\theta,\phi;x) + \gamma\|f_{\psi}(\mu_{\phi}(x)) - y\|^{2}$, a single stage at full variational weight rather than the reported annealing.

A formal development fixes the latent dimension, the measures and densities named above, defines $\mathcal{E}$, $\mathcal{K}$ and $\mathcal{L}$ by the displayed integrals with their finiteness hypotheses, defines the model interface as the tuple of encoder, decoder, code, predictor and regression loss, and defines a stage objective as the $\mathcal{D}$-expectation of the displayed integrand. Worth recording are the hypotheses that make each term meaningful: absolute continuity of the encoder with respect to the prior for the divergence term, finiteness of the encoder mean for the mean-based squared-error instance, and integrability over $\mathcal{D}$ for the objective. The continuous-latent bound is taken as a cited input rather than restated as a result here; the lower-bound pages of the machine-learning chapters are finite-latent and are comparisons, not prerequisites, so no duplicate bound is proposed. The surrogate-based design loop of the source is a separate object and belongs on its own page if it is stated.

## Context

Graduate. The model of Gómez-Bombarelli, Wei, Duvenaud, Hernández-Lobato, Sánchez-Lengeling, Sheberla, Aguilera-Iparraguirre, Hirzel, Adams and Aspuru-Guzik that opened continuous-space inverse design; the validity problem it filters around is what the SELFIES chapter of this roadmap addresses at the representation level.

## Sources

- Rafael Gómez-Bombarelli, Jennifer N. Wei, David Duvenaud, José Miguel Hernández-Lobato, Benjamín Sánchez-Lengeling, Dennis Sheberla, Jorge Aguilera-Iparraguirre, Timothy D. Hirzel, Ryan P. Adams and Alán Aspuru-Guzik, *Automatic Chemical Design Using a Data-Driven Continuous Representation of Molecules*, ACS Central Science 4 (2018) 268–276: the model is the paper's: it trains the autoencoder jointly on a property-prediction task, adding a multilayer perceptron that predicts property values from the representation the encoder produces and including “the regression error” in the loss (Introduction), and it reports the schedule, the variational loss annealed in by a sigmoid schedule after 29 epochs and the property loss annealed in at the same time (Methods), reported above as training detail rather than as a formula; the design loop is the section on optimization of molecules via properties, which fits a separate Gaussian-process surrogate. DOI [10.1021/acscentsci.7b00572](https://doi.org/10.1021/acscentsci.7b00572), arXiv:[1610.02415v3](https://arxiv.org/abs/1610.02415v3).
- Diederik P. Kingma and Max Welling, *Auto-Encoding Variational Bayes*, International Conference on Learning Representations 2014, Section 2.2, Eq. (3), for the continuous variational lower bound used above as notation for the two variational terms. arXiv:[1312.6114v11](https://arxiv.org/abs/1312.6114v11).
