# Two Boundary Wiener Diffusion Decision Process

The two-boundary Wiener diffusion decision process with constant real drift `v`,
separation `a > 0`, start `z ∈ [0,a]`, diffusion coefficient `s > 0`, and a standard
Brownian driver. It is the random pair of boundary choice and first exit time of
`X_t = z + v*t + s*W_t`, with evidence stopped at that time. This is also the integrated
form of `dX_t = v dt + s dW_t`, with initial value `z`. Free increments have mean `v*h`
and variance `s²*h`. Boundary starts terminate immediately. Zero drift is allowed;
a time-varying drift is outside this definition.

The probability-measure condition makes the random-pair interpretation explicit.
Measurability and path conclusions are almost sure because the Brownian prerequisite
only requires continuous paths and the initial value almost surely. Choice is undefined
when the exit time is infinite. The noise coefficient is a standard deviation per square
root of unit time: `s = 0.1` and `s = 1` are common conventions, whose parameter values
must be rescaled before comparison; neither convention restricts the positive parameter.

## Sources

- R. Ratcliff and G. McKoon, "The diffusion decision model: Theory and data for two-choice decision tasks", Neural Computation 20(4) (2008), 873–922, Section 2 and Figure 1, https://pmc.ncbi.nlm.nih.gov/articles/PMC2474742/; R. P. P. P. Grasman, E.-J. Wagenmakers and H. L. J. van der Maas, "On the mean and variance of response times under the diffusion model with an application to parameter estimation", Journal of Mathematical Psychology 53(2) (2009), 55–68, Equation (1) and Section 3.1; D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage times in Wiener diffusion models", Journal of Mathematical Psychology 53(4) (2009), 222–230, Section 1 and footnote 1; R. Ratcliff and F. Tuerlinckx, "Estimating parameters of the diffusion model: Approaches to dealing with contaminant reaction times and parameter variability", Psychonomic Bulletin & Review 9(3) (2002), 438–481, "The Diffusion Model".
