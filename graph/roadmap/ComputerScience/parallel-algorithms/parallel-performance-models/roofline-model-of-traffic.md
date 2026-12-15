# Roofline from measured traffic

For positive bandwidth and positive cache–DRAM
traffic `traffic`, use intensity `work / traffic`. The result is `bandwidth * (work / traffic)`
when `work < (peak / bandwidth) * traffic`, and `peak` otherwise. The identity holds for any
real peak rate and work.
