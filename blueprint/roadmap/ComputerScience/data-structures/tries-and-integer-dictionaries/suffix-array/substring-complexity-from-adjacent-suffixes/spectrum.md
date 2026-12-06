# Spectrum

Count distinct nonempty length-`k` words occurring in `s` exactly `r` times, allowing
overlapping starts. Absent words are not counted: `spectrum s k 0 = 0`. For `k = 0` or
`k > s.length` the count is zero for every `r`.
