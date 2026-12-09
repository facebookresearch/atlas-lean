# Rolling Cap

The vaccination cap of region `i` after `t` completed periods, used at decision `t + 1`:
one minus the region's allocations over periods `max(t - m_i + 1, 1)` through `t`, where `m_i` is
`turnover q i` and coordinate `j` of the history is period `j + 1`. At the empty history the cap
is one.
