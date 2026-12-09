# Linear cost

On every input `w` the decoder takes at most `w.length + 1` ticks (the extra
tick pays for a failing probe at the end of the input), and when it succeeds with unread suffix
`rest`, its ticks plus `rest.length` are at most `w.length`.
