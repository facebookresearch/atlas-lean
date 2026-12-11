# Linear Channel

Normalize and linearize one eight-bit sRGB channel (WCAG 2.2, relative luminance): for a
code $c \in \{0, \dots, 255\}$ with $c_s = c / 255$, the value is $c_s / 12.92$ if
$c_s \le 0.04045$ and $((c_s + 0.055) / 1.055)^{2.4}$ otherwise, with a real exponent.
