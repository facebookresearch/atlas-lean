# Separability trichotomy for binary data

Let `d ≥ 1` and `n ≥ 1`. For `n` observations with
features spanning `ℝ ^ d` and labels in `{−1, +1}`, exactly one of complete linear separability,
quasi-complete separation, and strict overlap holds.
Moreover, strict overlap holds if and only if the origin lies in the interior of
the convex hull of the signed feature vectors `z i = (y i) • x i`.

The statement assumes that the feature vectors span the ambient space.

## Sources

- A. Albert and J. A. Anderson, “On the existence of maximum likelihood estimates in logistic regression models”, Biometrika 71(1) (1984), 1–10, Section 2 (background on logistic separation), https://doi.org/10.1093/biomet/71.1.1
- Z. Ji and M. Telgarsky, “The implicit bias of gradient descent on nonseparable data”, COLT 2019, PMLR 99, 1772–1798, Section 2 (signed margins and the separable-data decomposition), https://proceedings.mlr.press/v99/ji19a.html
