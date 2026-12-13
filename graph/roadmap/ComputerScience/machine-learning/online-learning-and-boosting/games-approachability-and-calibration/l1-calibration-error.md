# L1 Calibration Error

Bucketed `ℓ₁` calibration error for real forecasts and binary outcomes: sum the signed
round errors within each distinct forecast bucket, then sum their absolute values and divide
by the horizon. The error of an empty sequence is zero.
