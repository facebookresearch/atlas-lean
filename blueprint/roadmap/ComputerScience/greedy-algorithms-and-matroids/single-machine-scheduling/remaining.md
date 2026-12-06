# Remaining

Remaining processing time of job `j` just before slot `t`: the processing
requirement minus the service received on slots `s < t`.

Nat subtraction truncates at zero, so over-served jobs report `0` remaining.
