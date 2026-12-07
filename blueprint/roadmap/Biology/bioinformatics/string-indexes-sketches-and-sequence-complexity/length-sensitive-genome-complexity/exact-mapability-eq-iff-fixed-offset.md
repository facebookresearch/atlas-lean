# Exact Mapability eq iff fixed Offset

If `t` matches `s` at the fixed offset `a`, then in any finite indexed genome with decidable
letter equality the exact counts agree iff each match of `t` at `(j,p)` is the match
at offset `a` of some copy of `s` starting at `(j,q)`, i.e. `q + a = p`. No uniqueness or
nonemptiness assumption is needed for this fixed-offset characterization.
