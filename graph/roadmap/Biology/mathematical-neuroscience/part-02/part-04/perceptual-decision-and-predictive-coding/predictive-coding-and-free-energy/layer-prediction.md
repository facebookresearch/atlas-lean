# Layer Prediction

For a layer `ℓ < L` the prediction is the top-down prediction `g_{ℓ+1}(x_{ℓ+1}; θ_{ℓ+1})`
of the latent one layer up (`g l (θ l)` applied to `x l` for `l : Fin L`); at the top
layer `L` it is the prior mean `μp`.
