# Model

An ideal constant-field DC motor, rigid lossless gear train, rotary load, and motor-shaft
incremental encoder. Angles and speeds are signed about the common shaft-axis direction;
`loadTorque` is an opposing torque, so the load absorbs `loadTorque * speed`.
The shared motor constant uses coherent SI units. Encoder resolution counts decoded increments
per revolution, with an unspecified phase offset and an ideal quantization error of at most
half a decoded count, as in Merry et al. §2.
The encoder hypothesis assumes no missed counts; it specifies no floor or rounding convention.
