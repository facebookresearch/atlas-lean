# Infection Matrix

The new-infection matrix of the reduced two-type model (index `0` humans, index `1`
mosquitoes). Its diagonal is zero. Entry `(0, 1)` is `a * b * exp (-μ / PDR)`, the rate at which
one infectious mosquito infects humans, where `exp (-μ / PDR)` is the mosquito's probability of
surviving the extrinsic incubation period `1 / PDR`. Entry `(1, 0)` is `a * c * M / N`, the rate
at which one infectious human infects mosquitoes, where `M = EFD * pEA * MDR / μ ^ 2` is the
disease-free adult mosquito abundance.
See Ryan et al. (2019), DOI: https://doi.org/10.1371/journal.pntd.0007213.
