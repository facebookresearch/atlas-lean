# Separability trichotomy for binary data

Let `d ≥ 1` and `n ≥ 1`. For `n` observations with
features spanning `ℝ ^ d` and labels in `{−1, +1}`, exactly one of complete linear separability,
quasi-complete separation, and strict overlap holds.
Moreover, strict overlap holds if and only if the origin lies in the interior of
the convex hull of the signed feature vectors `z i = (y i) • x i`.

The statement assumes that the feature vectors span the ambient space. The equivalence between
strict overlap and membership of the origin in the ordinary interior of the convex hull of the
signed feature vectors is derived here in Lean.

## Sources

- A. Albert and J. A. Anderson, *On the existence of maximum likelihood estimates in logistic regression models*, Biometrika 71(1) (1984), 1–10, §2 (background on logistic separation; not read; unverified), https://doi.org/10.1093/biomet/71.1.1.
- Z. Ji and M. Telgarsky, *The implicit bias of gradient descent on nonseparable data*, COLT 2019, PMLR 99, 1772–1798, §2, pp. 1774–1776 (background on signed margins and separable-data decomposition; the ordinary-interior equivalence is derived here), https://proceedings.mlr.press/v99/ji19a.html.
