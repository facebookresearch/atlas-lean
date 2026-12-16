# Execute

The effect of instruction `i` on state `s`, or `none` when it has no successor; each case
changes only the components it names. `label w` adds one to `pc`. `add rd rs rt`,
`addi rd rs w` and `movi rd w` set register `rd` to `registers rs + registers rt`,
`registers rs + w` and `w` respectively, and add one to `pc`. `bgt rs rt w` sets `pc` to `w`
if `registers rt < registers rs`, and adds one to it otherwise. `jd w` sets `pc` to `w`, and
`jmp rs` sets it to `registers rs`. `ld rd rs w` sets register `rd` to
`s.read (registers rs + w)` and adds one to `pc`. If `n ≤ registers rd + w`, `st rd w rs` sets
the data word at address `registers rd + w` to `registers rs` and adds one to `pc`; otherwise,
with that address in code, it gives `none`. `illegal` gives `none`. The normal-step relation
separately checks instruction fetch and the successor counter.
