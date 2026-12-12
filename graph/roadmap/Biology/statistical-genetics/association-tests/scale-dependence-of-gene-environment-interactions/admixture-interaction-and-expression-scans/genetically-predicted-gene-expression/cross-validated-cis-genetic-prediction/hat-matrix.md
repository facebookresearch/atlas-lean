# Hat Matrix

The BLUP hat matrix `H = σ_g² K V⁻¹`, where `V = σ_g² K + σ_e² I` is `Model.V`; applied to
the residuals `y - X β̂` it gives the in-sample BLUP `Model.blup`.
