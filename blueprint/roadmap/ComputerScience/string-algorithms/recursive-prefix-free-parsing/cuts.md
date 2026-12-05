# Cuts

All trigger starts in `s ++ e`, relative to `s`, when `e` is a width-`w` accepted terminal
window. At each letter test the next whole window, without skipping overlapping matches. On
raw inputs the endpoint is included unconditionally, even when `e` is not an accepted window.
