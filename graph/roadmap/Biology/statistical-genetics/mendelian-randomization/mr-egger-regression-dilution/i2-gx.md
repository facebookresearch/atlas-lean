# I2 GX

The exposure statistic `I²_GX = (Q_GX - (L - 1)) / Q_GX` of Bowden et al. (2016), where `L`
is the number of variants and `Q_GX` is Cochran's `Q` of the SNP–exposure estimates with
standard errors `seX`. It is not truncated at zero, so it may be negative. It is meaningful
for positive standard errors and nonzero `Q_GX`.
