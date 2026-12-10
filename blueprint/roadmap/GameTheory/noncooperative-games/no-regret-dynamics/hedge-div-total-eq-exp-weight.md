# Normalized Hedge is exponential reweighting by minus the scaled loss

For every rate `η`
and all `w ℓ : Fin n → ℝ`, the Hedge weights `Cslib.MachineLearning.Hedge.update η w ℓ` divided
by their total equal `MathlibExt.GameTheory.OptimisticHedge.expWeight w (fun i => -η * ℓ i)`.
