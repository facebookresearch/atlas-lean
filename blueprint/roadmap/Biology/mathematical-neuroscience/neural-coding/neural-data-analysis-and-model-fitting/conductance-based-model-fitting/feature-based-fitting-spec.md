# Normalized errors and Pareto optimality in feature-based fitting

Feature-based multiple
objective fitting for a fixed experimental stimulus. Parameters are finite real vectors in
`feasible` (in the source, maximal conductances); `model` gives the voltage response, and `feature`
extracts the selected response features. The experimental `mean` and `sd` summarize repeated
recordings. Positive standard deviations are required so the normalization is meaningful and zero
error is equivalent to agreement with the mean.

The normalized errors are minimized separately. Pareto dominance means weak improvement
in every feature and strict improvement in at least one; it is a strict partial order.
Mutually non-dominating vectors either coincide or improve different features. Pareto-optimal
parameters have no feasible dominator, and their objective-vector image is the Pareto front.
The final selection criterion is error strictly below two standard deviations in every feature.

## Sources

- S. Druckmann, Y. Banitt, A. Gidon, F. Schürmann, H. Markram, and I. Segev, "A novel multiple objective optimization framework for constraining conductance-based neuron models by experimental data", Frontiers in Neuroscience 1 (2007), Methods, Eqs. 1–3 and "Feature-based error functions", and Results (Fig. 5) and Discussion for the two-standard-deviation criterion, https://doi.org/10.3389/neuro.01.1.1.001.2007.
