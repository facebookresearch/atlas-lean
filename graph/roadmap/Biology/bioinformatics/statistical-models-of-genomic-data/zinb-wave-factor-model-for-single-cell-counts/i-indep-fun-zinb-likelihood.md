# Gene counts are independent under the scVI likelihood

For batch `s`, latent state `z`
and scaling factor `ℓ ≥ 0`, the coordinates `x ↦ x_g` are mutually independent under
`p(x ∣ z, ℓ, s)`.

## Sources

- Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic model" (each expression value is drawn independently).
