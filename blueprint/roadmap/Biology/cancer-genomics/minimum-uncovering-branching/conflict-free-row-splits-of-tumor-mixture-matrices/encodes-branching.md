# Encodes Branching

A branching is encoded by `k`, one representative column per support, and `k` parent
pointers. Pointer `0` means no outgoing arc; pointer `j+1` selects the support numbered `j`.
