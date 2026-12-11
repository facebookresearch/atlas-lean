# Blood Rate

Perfusion-limited central-blood rate: the time derivative of the blood concentration `Cb`
in a blood pool of volume `Vb`, with cardiac output `Qco`, direct blood elimination clearance
`CLb`, intravenous input rate `u` and venous return `venous` (the summed organ effluents
`∑ i, Q i * (Ci / Kp i)`), namely `(u + venous - Qco * Cb - CLb * Cb) / Vb`. In the model
`Vb > 0`, so this is the source balance
`Vb * dCb/dt = u + venous - Qco * Cb - CLb * Cb` divided by `Vb`.
